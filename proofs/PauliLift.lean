import PauliAverage
import PauliStep
import MatrixRigidity

/-! Rank growth by successive translated restrictions. -/
namespace PauliLift
open Module LinearMap PauliAverage

variable {K V Y I : Type} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [Fintype I] [Nonempty I]

private theorem shrink {N r j j' h x : ℕ} (hN : 0 < N)
    (hX : j+x+r = N) (hj : j ≤ r) (hj' : j' ≤ r)
    (hgain : x*(r-j) ≤ N*h) (hstep : j+h ≤ j') :
    (r : ℝ) - j' ≤ ((r : ℝ) - j) * (2*r/N) := by
  have hstep' : N*(r-j') + N*h ≤ N*(r-j) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hsum : N*(r-j') ≤ 2*r*(r-j) := by
    have hmul := Nat.mul_le_mul_right (r-j) (show N ≤ x + 2*r by omega)
    rw [Nat.add_mul] at hmul
    omega
  have hc : (N : ℝ)*((r : ℝ)-j') ≤ 2*r*(r-j : ℝ) := by
    exact_mod_cast (show N*(r-j') ≤ 2*r*(r-j) from hsum)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (N : ℝ))]
  linarith only [hc]

/-- One translated restriction realizes the contraction of the missing rank.
    The input and target dimensions add up to the ambient dimension. -/
private theorem one_step (P : I → V ≃ₗ[K] V) (hirr : PauliAverage.Irreducible P)
    (hp : ∀ U, Permutes P U) (W : Submodule K V) (F : V →ₗ[K] Y)
    (hf : range F = ⊤) (hd : finrank K W + finrank K Y = finrank K V)
    (hn : 0 < finrank K V) (B : W →ₗ[K] Y) :
    ∃ (i : I) (t : K), (finrank K Y : ℝ) -
      finrank K (range (B + t • (F.comp (P i).toLinearMap).domRestrict W)) ≤
      ((finrank K Y : ℝ) - finrank K (range B)) * (2*finrank K Y / finrank K V) := by
  let U := (ker B).map W.subtype
  let L := (range B).mkQ.comp F
  have hL : range L = ⊤ := by
    unfold L
    rw [range_comp_of_range_eq_top _ hf]
    exact range_eq_top.mpr (range B).mkQ_surjective
  obtain ⟨i,hi⟩ := select_image P hirr U (hp U) L
  let C := (F.comp (P i).toLinearMap).domRestrict W
  have hg : range (PauliStep.gain B C) = (U.map (P i).toLinearMap).map L := by
    rw [PauliStep.gain, range_domRestrict, ← Submodule.map_comp]
    unfold U
    rw [← Submodule.map_comp]
    rfl
  have hU : finrank K U = finrank K (ker B) := W.finrank_map_subtype_eq _
  have hq : finrank K (range L) = finrank K Y - finrank K (range B) := by
    rw [hL, finrank_top]
    have := (range B).finrank_quotient_add_finrank
    omega
  rw [hU, hq, ← hg] at hi
  obtain ⟨t,_,ht⟩ := PauliStep.rank_step B C
  refine ⟨i,t,shrink hn ?_ (range B).finrank_le (range (B+t • C)).finrank_le hi ht⟩
  rw [B.finrank_range_add_finrank_ker, hd]

/-- The predicate records the available representations after ℓ steps. An
    application below uses it to count nonzero entries in every column. -/
theorem full_image (P : I → V ≃ₗ[K] V) (hirr : PauliAverage.Irreducible P)
    (hp : ∀ U, Permutes P U) (W : Submodule K V) (F : V →ₗ[K] Y)
    (hf : range F = ⊤) (hd : finrank K W + finrank K Y = finrank K V)
    (hn : 0 < finrank K V) (cost : ℕ → (W →ₗ[K] Y) → Prop)
    (hz : cost 0 0)
    (hadd : ∀ m B, cost m B → ∀ i (t : K),
      cost (m+1) (B + t • (F.comp (P i).toLinearMap).domRestrict W))
    {ℓ : ℕ} (hℓ : (finrank K Y : ℝ) * (2*finrank K Y / finrank K V)^ℓ < 1) :
    ∃ B, cost ℓ B ∧ Function.Surjective B := by
  let q : ℝ := 2*finrank K Y / finrank K V
  have hq : 0 ≤ q := by unfold q; positivity
  have iter (m : ℕ) : ∃ B, cost m B ∧
      (finrank K Y : ℝ) - finrank K (range B) ≤ (finrank K Y : ℝ) * q^m := by
    induction m with
    | zero => exact ⟨0,hz,by simp⟩
    | succ m ih =>
      obtain ⟨B,hB,hj⟩ := ih
      obtain ⟨i,t,ht⟩ := one_step P hirr hp W F hf hd hn B
      refine ⟨_,hadd m B hB i t,ht.trans ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hj hq
  obtain ⟨B,hB,hj⟩ := iter ℓ
  refine ⟨B,hB,range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h : (finrank K Y : ℝ) < (finrank K (range B) : ℝ) + 1 := by
    linarith only [hj.trans_lt hℓ]
  have h' : finrank K Y < finrank K (range B) + 1 := by exact_mod_cast h
  exact le_antisymm (range B).finrank_le (by omega)

#print axioms full_image
end PauliLift
