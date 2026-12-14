import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-!
# Intersection bound from an irreducible action on subspaces

The orbit may be projective: only its action on the Grassmannian has to
permute the indexed subspaces. Scalars in the product law need no tracking.
All ranks, sums and cross multiplications are in the natural numbers.
The proof of the bound uses an auxiliary integer score. No division by
the group order in the coefficient field is used.
-/

namespace PauliAverage

open Module

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Trivial invariant subspaces for the family of linear maps. -/
def Irreducible (P : I → V ≃ₗ[K] V) : Prop :=
  ∀ X : Submodule K V, (∀ i, X.map (P i).toLinearMap = X) → X = ⊥ ∨ X = ⊤

/-- Each operator permutes the indexed orbit of the fixed subspace. -/
def Permutes (P : I → V ≃ₗ[K] V) (U : Submodule K V) : Prop :=
  ∀ i, ∃ e : Equiv.Perm I, ∀ j,
    (U.map (P j).toLinearMap).map (P i).toLinearMap = U.map (P (e j)).toLinearMap

private theorem dim_inter_super (U X Y : Submodule K V) :
    finrank K (X ⊓ U : Submodule K V) + finrank K (Y ⊓ U : Submodule K V) ≤
    finrank K ((X ⊔ Y) ⊓ U : Submodule K V) + finrank K ((X ⊓ Y) ⊓ U : Submodule K V) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (Submodule.finrank_mono
      (sup_le (inf_le_inf_right U le_sup_left) (inf_le_inf_right U le_sup_right)))
    (Submodule.finrank_mono (by simp [inf_left_comm, inf_comm]))

/-- Supermodularity plus invariance and irreducibility force a maximum
at one of the two trivial subspaces, even over an infinite field. -/
theorem maximum_at_endpoint (P : I → V ≃ₗ[K] V) (hirr : Irreducible P)
    (f : Submodule K V → ℤ) (hb : ∃ b, ∀ X, f X ≤ b)
    (hs : ∀ X Y, f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y))
    (hi : ∀ i X, f (X.map (P i).toLinearMap) = f X)
    (X : Submodule K V) : f X ≤ max (f ⊥) (f ⊤) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨m, ⟨X₀,h₀⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ Y, f Y = n)
    ⟨b, by rintro _ ⟨Y,rfl⟩; exact hb Y⟩ ⟨f X, X, rfl⟩
  obtain ⟨k, ⟨W, hw, hdim⟩, hk⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ Y : Submodule K V, f Y = m ∧ (finrank K Y : ℤ) = n)
    ⟨(finrank K V : ℤ), by
      rintro _ ⟨Y,_,rfl⟩
      exact_mod_cast Y.finrank_le⟩
    ⟨_, X₀, h₀, rfl⟩
  have hall (Y : Submodule K V) : f Y ≤ m := hm _ ⟨Y,rfl⟩
  have stable (i : I) : W.map (P i).toLinearMap = W := by
    let Y := W.map (P i).toLinearMap
    have hy : f Y = m := (hi i W).trans hw
    have hmax : f (W ⊔ Y) = m := by
      have h := hs W Y
      have hu := hall (W ⊔ Y)
      have hl := hall (W ⊓ Y)
      omega
    have hge : W ⊔ Y = W := by
      have hbound := hk _ ⟨W ⊔ Y, hmax, rfl⟩
      have hle : W ≤ W ⊔ Y := le_sup_left
      have hdim' := Submodule.finrank_mono hle
      exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
    exact Submodule.eq_of_le_of_finrank_eq (show Y ≤ W from hge ▸
      (show Y ≤ W ⊔ Y from le_sup_right)) ((P i).finrank_map_eq W)
  have hx : f X ≤ f W := hw.symm ▸ hall X
  rcases hirr W stable with rfl|rfl
  · exact hx.trans (le_max_left _ _)
  · exact hx.trans (le_max_right _ _)

variable [Fintype I]

noncomputable def total (P : I → V ≃ₗ[K] V) (U X : Submodule K V) : ℕ :=
  ∑ i, finrank K (X ⊓ U.map (P i).toLinearMap : Submodule K V)

omit [FiniteDimensional K V] in
private theorem total_invariant (P : I → V ≃ₗ[K] V) (U : Submodule K V)
    (hp : Permutes P U) (i : I) (X : Submodule K V) :
    total P U (X.map (P i).toLinearMap) = total P U X := by
  obtain ⟨e,he⟩ := hp i
  unfold total
  rw [← Equiv.sum_comp e (fun j =>
    finrank K (X.map (P i).toLinearMap ⊓ U.map (P j).toLinearMap : Submodule K V))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← he j, ← Submodule.map_inf _ (P i).injective]
  exact (P i).finrank_map_eq _

/-- Mean intersection dimension, after clearing denominators. -/
theorem average_le (P : I → V ≃ₗ[K] V) (hirr : Irreducible P)
    (U : Submodule K V) (hp : Permutes P U) (X : Submodule K V) :
    finrank K V * total P U X ≤ Fintype.card I * finrank K U * finrank K X := by
  let f (Y : Submodule K V) : ℤ :=
    ↑(finrank K V * total P U Y) - ↑(Fintype.card I * finrank K U * finrank K Y)
  have hb : ∃ b, ∀ Y, f Y ≤ b := by
    refine ⟨↑(finrank K V * (Fintype.card I * finrank K V)), ?_⟩
    intro Y
    have ht : total P U Y ≤ Fintype.card I * finrank K V := by
      calc
        _ ≤ ∑ _ : I, finrank K V := Finset.sum_le_sum fun i _ =>
          (Y ⊓ U.map (P i).toLinearMap : Submodule K V).finrank_le
        _ = _ := by simp
    have h := Nat.mul_le_mul_left (finrank K V) ht
    unfold f
    omega
  have hs (Y Z : Submodule K V) : f Y + f Z ≤ f (Y ⊔ Z) + f (Y ⊓ Z) := by
    have h : total P U Y + total P U Z ≤ total P U (Y ⊔ Z) + total P U (Y ⊓ Z) := by
      unfold total
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => dim_inter_super _ _ _
    have ht := Nat.mul_le_mul_left (finrank K V) h
    have hd := congrArg (fun n => Fintype.card I * finrank K U * n)
      (Submodule.finrank_sup_add_finrank_inf_eq Y Z)
    rw [Nat.mul_add, Nat.mul_add] at hd ht
    unfold f
    omega
  have hi (i : I) (Y : Submodule K V) : f (Y.map (P i).toLinearMap) = f Y := by
    unfold f
    rw [total_invariant P U hp, (P i).finrank_map_eq]
  have hf := maximum_at_endpoint P hirr f hb hs hi X
  have hbot : f ⊥ = 0 := by
    have ht : total P U ⊥ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [bot_inf_eq, finrank_bot]
    simp [f, ht]
  have htop : f ⊤ = 0 := by
    have ht : total P U ⊤ = Fintype.card I * finrank K U := by
      calc
        _ = ∑ _ : I, finrank K U := by
          apply Finset.sum_congr rfl
          intro i _
          rw [top_inf_eq, (P i).finrank_map_eq]
        _ = _ := by simp
    simp [f, ht, mul_comm, mul_assoc, mul_left_comm]
  rw [hbot, htop, max_self] at hf
  unfold f at hf
  omega

variable [Nonempty I]

/-- Select one translate by comparison with the average. -/
theorem select_one (P : I → V ≃ₗ[K] V) (hirr : Irreducible P)
    (U : Submodule K V) (hp : Permutes P U) (X : Submodule K V) :
    ∃ i, finrank K V * finrank K (X ⊓ U.map (P i).toLinearMap : Submodule K V) ≤
      finrank K U * finrank K X := by
  have h := average_le P hirr U hp X
  unfold total at h
  rw [Finset.mul_sum, mul_assoc (Fintype.card I)] at h
  have h' : (∑ i, finrank K V *
      finrank K (X ⊓ U.map (P i).toLinearMap : Submodule K V)) ≤
      ∑ _ : I, finrank K U * finrank K X := h.trans (by simp)
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h'
  exact ⟨i,hi⟩

/-- Two successive selections give the cubic bound used for the sparse bases. -/
theorem select_two (P : I → V ≃ₗ[K] V) (hirr : Irreducible P)
    (U : Submodule K V) (hp : Permutes P U) :
    ∃ i j, (finrank K V)^2 *
      finrank K ((U ⊓ U.map (P i).toLinearMap) ⊓ U.map (P j).toLinearMap :
        Submodule K V) ≤ (finrank K U)^3 := by
  obtain ⟨i, hi⟩ := select_one P hirr U hp U
  obtain ⟨j, hj⟩ := select_one P hirr U hp (U ⊓ U.map (P i).toLinearMap)
  refine ⟨i,j,?_⟩
  rw [pow_two, mul_assoc]
  refine (Nat.mul_le_mul_left _ hj).trans ?_
  rw [mul_left_comm, pow_succ, pow_two, mul_comm _ (finrank K U)]
  exact Nat.mul_le_mul_left _ hi

/-- A greedy extension of a partial span shrinks its codimension. -/
theorem greedy_codimension (P : I → V ≃ₗ[K] V) (hirr : Irreducible P)
    (U : Submodule K V) (hp : Permutes P U) (W : Submodule K V) :
    ∃ i, (finrank K V - finrank K (W ⊔ U.map (P i).toLinearMap : Submodule K V)) *
        finrank K V ≤ (finrank K V - finrank K W) * (finrank K V - finrank K U) := by
  obtain ⟨i,hi⟩ := select_one P hirr U hp W
  refine ⟨i,?_⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W (U.map (P i).toLinearMap)
  rw [(P i).finrank_map_eq] at hdim
  have hs := (W ⊔ U.map (P i).toLinearMap : Submodule K V).finrank_le
  zify [W.finrank_le,U.finrank_le,hs] at hi hdim ⊢
  nlinarith [congrArg (fun n : ℤ => (finrank K V : ℤ) * n) hdim]

/-- For a free choice of domain U and linear map L, a translate of U
has image of dimension at least the product of their fractional ranks. -/
theorem select_image {Y : Type*} [AddCommGroup Y] [Module K Y]
    (P : I → V ≃ₗ[K] V) (hirr : Irreducible P) (U : Submodule K V)
    (hp : Permutes P U) (L : V →ₗ[K] Y) :
    ∃ i, finrank K U * finrank K (LinearMap.range L) ≤
      finrank K V * finrank K ((U.map (P i).toLinearMap).map L) := by
  obtain ⟨i, hi⟩ := select_one P hirr U hp (LinearMap.ker L)
  refine ⟨i,?_⟩
  let S := U.map (P i).toLinearMap
  have hs := (L.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← S.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm S] at hs
  have he : finrank K S = finrank K U := (P i).finrank_map_eq U
  have hh := congrArg (fun n : ℕ => finrank K V * n) hs
  have hr := congrArg (fun n : ℕ => finrank K U * n) L.finrank_range_add_finrank_ker
  rw [Nat.mul_add, he, Nat.mul_comm (finrank K V) (finrank K U)] at hh
  rw [Nat.mul_add] at hr
  change finrank K V * finrank K (LinearMap.ker L ⊓ S : Submodule K V) ≤ _ at hi
  change _ ≤ finrank K V * finrank K (S.map L)
  omega

#print axioms select_image
#print axioms greedy_codimension
#print axioms average_le
#print axioms select_two

end PauliAverage
