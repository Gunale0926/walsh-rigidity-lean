#!/usr/bin/env bash
# Usage: [JOBS=4] [CACHE_DIR=/path/to/trusted/build] ./reproduce.sh [Module ...]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
cache=${CACHE_DIR:-}
if [[ -n $cache ]]; then cache=$(cd "$cache" && pwd -P); fi
for name in "$@"; do
  if [[ ! $name =~ ^[A-Za-z][A-Za-z0-9_]*$ || ! -f "$here/proofs/$name.lean" ]]; then
    echo "Unknown proof module: $name" >&2
    exit 2
  fi
done

work=$(mktemp -d "${TMPDIR:-/tmp}/walsh-verify.XXXXXXXX")
cd "$work"
work=$(pwd -P)
echo "Verification directory $work"
export JOBS=${JOBS:-4} LEAN_NUM_THREADS=2 GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
mkdir local objects logs
cp "$here"/proofs/*.lean local/
cp "$here/build.py" .
need=$(python3 build.py --plan "$@")

toolchain=leanprover/lean4:v4.34.1
[[ $(cat "$here/lean-toolchain") == "$toolchain" ]]
# A new checkout is detached. Also accept an existing checkout on a local branch.
dependency() {
  local dir=$1 repo=$2 rev=$3 head
  if [[ -n $cache ]]; then
    head=$(cat "$cache/$dir/.git/HEAD")
    if [[ $head == 'ref: '* ]]; then head=$(cat "$cache/$dir/.git/${head#ref: }"); fi
  else
    git init -q "$dir"
    git -C "$dir" remote add origin "https://github.com/$repo.git"
    if [[ $dir == upstream ]]; then
      git -C "$dir" config remote.origin.promisor true
      git -C "$dir" config remote.origin.partialclonefilter blob:none
      git -C "$dir" fetch -q --depth=1 --filter=blob:none origin "$rev"
      git -C "$dir" sparse-checkout init --cone
      git -C "$dir" sparse-checkout set --stdin < "$here/upstream-paths.txt"
    else
      git -C "$dir" fetch -q --depth=1 origin "$rev"
    fi
    git -C "$dir" checkout -q --detach "$rev"
    head=$(git -C "$dir" rev-parse HEAD)
  fi
  [[ $head == "$rev" ]] || { echo "Expected $repo at $rev, found $head" >&2; exit 1; }
}

dependency ml leanprover-community/mathlib4 d13f23b723b8a846827a245b89c10fc7d3f11612
[[ $(cat "${cache:-$work}/ml/lean-toolchain") == "$toolchain" ]]
if [[ -n $cache ]]; then
  cp "$cache/leanpath" "$cache/path.tmp" .
else
  export ELAN_HOME="$work/engine"
  elan toolchain install "$toolchain"
  (
    cd ml
    lake exe cache get
    lake env printenv LEAN_PATH >../path.tmp
    lake env which lean >../leanpath
  )
fi
lean=$(cat leanpath)
"$lean" --version
[[ $("$lean" --githash) == 5045d0056413266e57c625dcd7c365b10e377c52 ]] ||
  { echo "Unexpected Lean build" >&2; exit 1; }
# leanchecker otherwise resolves the ambient 'lean' command to find its imports.
export PATH="$(dirname "$lean"):$PATH"
export LEAN_SYSROOT="$("$lean" --print-prefix)"

if [[ $need == upstream ]]; then
  dependency upstream openai/math 0a7d702ba75db81ba09de7600adeefcd637588c1
  dependency fixed harfe/fixed-point-theorems-lean4 770940ddf9878cf61952ed53d910b92bca841838
  dependency lemmata ZIB-IOL/lemmata a2dd430f283febd755a6ee6932d0b0fdabfb330c
  [[ $(cat "${cache:-$work}/upstream/lean/lean-toolchain") == "$toolchain" ]]
  if [[ -n $cache ]]; then
    for lib in OAI FixedPointTheorems Lemmata; do
      [[ -d "$cache/objects/$lib" ]] || { echo "Missing cached $lib" >&2; exit 1; }
      ln -s "$cache/objects/$lib" "objects/$lib"
    done
  else
    git -C fixed apply "$work/upstream/lean/patches/fixed-point-theorems-lean4341.patch"
    git -C lemmata apply "$work/upstream/lean/patches/lemmata-lean4341.patch"
  fi
fi
CACHE_DIR="$cache" python3 -u build.py "$@" 2>&1 | tee build.log
echo "Verification output $work"
