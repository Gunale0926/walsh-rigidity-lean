# Walsh–Hadamard rigidity in Lean 4

**[Paper (PDF, 23 pages)](paper.pdf)** · **[arXiv:2612.21418](https://arxiv.org/abs/2612.21418)** · Separating $\mathsf{PH}^{\mathrm{cc}}$ from $\mathsf{PSPACE}^{\mathrm{cc}}$ via Walsh–Hadamard Rigidity

Yang Cao, Haoran Qi, and Hanzhi Wang

This repository formalizes the paper’s six main results.

Let $N=2^n$ with $n\ge100$. Over every field of characteristic different from two, a matrix of rank at most $2^{\sqrt n}$ differs from the Walsh–Hadamard matrix in **strictly more than $N^2/512$ entries**. The Lean conclusion is `4^n < 512 * edits (walsh n K) A`. Rank budgets are real.

## Proof index

| Paper | Lean entry points |
|---|---|
| Theorem 1.1 | [walsh_all_fields](proofs/WalshAnyField.lean) gives the explicit bound above. |
| Theorem 1.2 | [walsh_curve](proofs/WalshAnyField.lean) gives the two finite inequalities. [walsh_polynomial_rank](proofs/PolynomialRank.lean) gives the eventual exponent loss $\sqrt{8\sqrt 2/n}$. |
| Theorem 1.3 | [walsh_below_half](proofs/LinearRigidity.lean) applies Theorem 5.4 for $0<\alpha<1/2$. [walsh_half_exact](proofs/HalfUpper.lean) constructs a matrix of rank $N/2$ with exactly $N$ or $2N$ edits for $n\ge2$ in characteristic different from two. |
| Corollary 1.4 | [IP_separation and PHcc_ssubset_PSPACEcc](proofs/Separation.lean) use the rectangle-tree definitions. |
| Theorem 1.5 | [walsh_rank_error](proofs/ErrorAndSparsity.lean) gives uniform bounds for $0<\varepsilon\le\varepsilon_0<1/2$ over the ternary field. [probRank_eq_minRank](proofs/ProbabilisticRank.lean) proves the pointwise probabilistic interpretation. |
| Theorem 1.6 | [walsh_linear_rigidity](proofs/LinearRigidity.lean) proves both terms of the maximum for $n\ge3$ and real $2\le d\le n$. See [walsh_drop_relative](proofs/HighDrop.lean) and [walsh_sparse_approximation](proofs/ErrorAndSparsity.lean) for the relative error and simultaneous row and column bounds. |
| Theorem 3.1 | [abelian_tradeoff and abelian_high_tradeoff](proofs/Variable.lean) give both strict bounds with $2^{-9a^2}$ for $1\le a\le\sqrt{\log_2 N}/10$. |
| Lemma 4.1 | [sparse_parity](proofs/ParityApprox.lean) uses an 81-ary carry tree for independent Bernoulli bits with arbitrary means. |
| Corollary 4.2 | [walsh_near_half](proofs/NearHalf.lean) proves the equivalence for arbitrary error sequences $0<\varepsilon_n<1/2$ using [complex characters](proofs/NearHalfMix.lean). |
| Theorem 5.4 | [fixed_table](proofs/FixedTable.lean) proves the explicit character-table bound for $m=\log_2 N\ge 16\log_2(4/\varepsilon)$. |
| Lemma 6.1, Walsh case | [walsh_tensor_test](proofs/TensorCriterion.lean) uses [tensor powers of the kernel](proofs/TensorSpanning.lean), [greedy covering](proofs/TensorGreedy.lean), [sparse factors](proofs/TensorPrice.lean) and [the limit](proofs/TensorLimit.lean). |
| Proposition 6.2 | [walsh_eighth and walsh_quarter](proofs/LinearRigidity.lean) prove the strict bounds with $\sqrt n/32$ at rank $N/8$ for $n\ge1$ and $\sqrt n/1024$ at rank $N/4$ for $n\ge3$. |

## Relation to the paper

[OneSplit](proofs/OneSplit.lean) checks the introductory example. [Sharp](proofs/Sharp.lean) uses the bisector from [Lemma 3.2](proofs/Curve.lean). The spectral input is imported in [FromEveryField](proofs/FromEveryField.lean). The rank lower bound at fixed error uses [zero filling and majority](proofs/ErrorLowerMajority.lean) followed by [the tail estimate](proofs/ErrorLowerAmplify.lean).

As in the paper, [Interpolation](proofs/ParityInterpolate.lean) uses finite differences in the binomial basis, and [BlockLowerCount](proofs/BlockLowerCount.lean) deletes rows and columns to expose an unchanged rectangle.

The tensor-cover proof specializes to Walsh matrices. [PH](proofs/Hierarchy.lean) and [PSPACE](proofs/PSPACE.lean) impose eventual bounds on depth and fan-in. The elementary size conversion is implicit. A tree of fan-in at most $s$ and depth $h$ has at most $(s+1)^{h+1}$ nodes.

## Reproduce

Use Bash, Git, Python 3.9+, [elan](https://github.com/leanprover/elan) and network access. Run from the repository root.

```sh
./reproduce.sh                        # all local proofs
./reproduce.sh OneSplit Sharp Curve   # scalar checks with Mathlib
./reproduce.sh LinearRigidity ErrorAndSparsity ProbabilisticRank
./reproduce.sh PolynomialRank Separation NearHalf FixedTable
```

The [script](reproduce.sh) installs Lean 4.34.1 in a temporary directory, obtains the pinned Mathlib cache, and builds the required sources from [OpenAI/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) and its dependencies. A full first build can take hours. Each local module is compiled and replayed with `leanchecker`. The driver checks the reported axioms against `propext`, `Classical.choice` and `Quot.sound`. Imports are trusted during each replay.

Set `JOBS=2` to reduce parallelism. For a repeat run, `CACHE_DIR` may point to the verification directory printed by a trusted full build from the same upstream revisions. Local proofs are always rebuilt. No external sources or compiled objects are bundled.

The authors developed this formalization with AI assistance.
