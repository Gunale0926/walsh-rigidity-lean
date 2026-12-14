import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace


/-!
# Rank gain in a linear pencil

Given two maps B,C, choose t over an infinite field so that the rank
of B+tC is at least rank B plus the rank of C from ker B to coker B.
The only excluded slopes used by this proof are zero and a finite spectrum.
-/

open Module

namespace PauliStep

variable {K X Y : Type*} [Field K] [Infinite K] [AddCommGroup X] [Module K X]
  [FiniteDimensional K X] [AddCommGroup Y] [Module K Y]

/-- Restriction of C to the old kernel, followed by the quotient. -/
def gain (B C : X →ₗ[K] Y) :
    (LinearMap.ker B) →ₗ[K] (Y ⧸ LinearMap.range B) :=
  ((LinearMap.range B).mkQ.comp C).domRestrict (LinearMap.ker B)

/-- A single choice of a nonzero coefficient realizes the full rank gain. -/
theorem rank_step (B C : X →ₗ[K] Y) :
    ∃ t : K, t ≠ 0 ∧
      finrank K (LinearMap.range B) + finrank K (LinearMap.range (gain B C)) ≤
      finrank K (LinearMap.range (B + t • C)) := by
  let S := (LinearMap.range B).comap C
  let H := LinearMap.ker B ⊓ S
  obtain ⟨W,hW⟩ := H.exists_isCompl
  let Z := W ⊓ S
  have hinj : LinearMap.ker (B.domRestrict Z) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have hzH : (z : X) ∈ H := ⟨LinearMap.mem_ker.mpr hz,z.property.2⟩
    exact Subtype.ext (Submodule.disjoint_def.mp hW.disjoint _ hzH z.property.1)
  obtain ⟨L,hL⟩ := (B.domRestrict Z).exists_leftInverse_of_injective hinj
  let D : Module.End K Z := L.comp (C.domRestrict Z)
  obtain ⟨a,ha⟩ := ((Module.End.finite_spectrum D).insert 0).exists_notMem
  rw [Set.mem_insert_iff, not_or] at ha
  refine ⟨-a⁻¹, neg_ne_zero.mpr (inv_ne_zero ha.1), ?_⟩
  let T := B + (-a⁻¹) • C
  have ht : LinearMap.ker (T.domRestrict W) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    change B w + (-a⁻¹) • C w = 0 at hw
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hw
    have hC : C w = a • B w := by
      rw [hw, smul_smul, mul_inv_cancel₀ ha.1, one_smul]
    let z : Z := ⟨w, w.property, Submodule.mem_comap.mpr
      (LinearMap.mem_range.mpr ⟨a • (w : X), by rw [map_smul, ← hC]⟩)⟩
    have heig : D z = a • z := by
      have hlz := LinearMap.congr_fun hL z
      change L (B w) = z at hlz
      change L (C w) = a • z
      rw [hC, map_smul, hlz]
    have hz : z = 0 := by
      by_contra hn
      apply ha.2
      exact Module.End.hasEigenvalue_iff_mem_spectrum.mp
        (Module.End.hasEigenvalue_of_hasEigenvector (x := z)
          (Module.End.hasEigenvector_iff.mpr
            ⟨Module.End.mem_eigenspace_iff.mpr heig,hn⟩))
    exact Subtype.ext (congrArg (fun u : Z => (u : X)) hz)
  have hle : finrank K W ≤ finrank K (LinearMap.range T) := by
    rw [← LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp ht)]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range W.subtype T)
  have hg := (gain B C).finrank_range_add_finrank_ker
  have hh : finrank K (LinearMap.ker (gain B C)) = finrank K H := by
    unfold gain
    rw [LinearMap.ker_domRestrict, LinearMap.ker_comp, Submodule.ker_mkQ,
      ← (LinearMap.ker B).finrank_map_subtype_eq, Submodule.map_comap_subtype]
  rw [hh] at hg
  have hb := B.finrank_range_add_finrank_ker
  have hc := Submodule.finrank_add_eq_of_isCompl hW
  change _ ≤ finrank K (LinearMap.range T)
  omega

#print axioms rank_step

end PauliStep
