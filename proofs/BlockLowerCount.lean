import BlockLowerRank

/-! Count edits by deleting rows and columns to expose an unchanged rectangle. -/
namespace RectangleRigidity
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} {K : Type} [Field K]

private theorem rectangle_budget {t q u r s a b : ℕ} (hr : r + q ≤ t) (hu : u ≤ t)
    (ha : t ≤ a + u) (hb : t + u ≤ b + s) (hab : a*b ≤ t*r) :
    t*q + u*s ≤ t*s + u*u := by
  zify at *
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (Int.natCast_nonneg b),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb),
    mul_nonneg (Int.natCast_nonneg t) (sub_nonneg.mpr hr)]

/-- Select u edits, delete their rows and delete the columns of all remaining
    edits. The resulting submatrix agrees with A, hence has rank at most rank A. -/
private theorem cut_bound (hK : ringChar K ≠ 2) (A : Matrix (Bits n) (Bits n) K)
    {q u : ℕ} (hr : A.rank + q ≤ 2^n)
    (hu : u ≤ 2^n) (hus : u ≤ edits (walsh n K) A) :
    2^n*q + u*edits (walsh n K) A ≤ 2^n*edits (walsh n K) A + u*u := by
  let E := univ.filter fun p : Bits n × Bits n => walsh n K p.1 p.2 ≠ A p.1 p.2
  have hE : E.card = edits (walsh n K) A := by
    simp only [E, edits, card_filter, Fintype.sum_prod_type]
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq (hus.trans_eq hE.symm)
  let R := univ \ U.image Prod.fst
  let C := univ \ (E \ U).image Prod.snd
  have ht : Fintype.card (Bits n) = 2^n := by simp [Bits, ZMod.card]
  have ha : 2^n ≤ R.card + u := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ht]
    have h := card_image_le (f := Prod.fst) (s := U)
    omega
  have hb : 2^n + u ≤ C.card + edits (walsh n K) A := by
    unfold C
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ht]
    have h := card_image_le (f := Prod.snd) (s := E \ U)
    rw [card_sdiff_of_subset hU] at h
    omega
  have eq : (walsh n K).submatrix ((↑) : R → Bits n) ((↑) : C → Bits n) =
      A.submatrix ((↑) : R → Bits n) ((↑) : C → Bits n) := by
    ext x y
    by_contra h
    have hxy : (x.val, y.val) ∈ E := mem_filter.mpr ⟨mem_univ _, h⟩
    by_cases hm : (x.val, y.val) ∈ U
    · exact (mem_sdiff.mp x.property).2 (mem_image_of_mem Prod.fst hm)
    · exact (mem_sdiff.mp y.property).2
        (mem_image_of_mem Prod.snd (mem_sdiff.mpr ⟨hxy, hm⟩))
  have rank := walsh_submatrix_rank hK R C
  rw [eq] at rank
  exact rectangle_budget hr hu ha hb
    (rank.trans (Nat.mul_le_mul_left _ (Matrix.rank_submatrix_le _ _ _)))

theorem walsh_rank_drop (hK : ringChar K ≠ 2) (A : Matrix (Bits n) (Bits n) K)
    {q : ℕ} (hr : A.rank + q ≤ 2^n) : q ≤ edits (walsh n K) A := by
  have h := cut_bound hK A hr (Nat.zero_le _) (Nat.zero_le _)
  simp only [zero_mul, add_zero] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- The finite block estimate for an arbitrary integer rank drop q.
    Use u = floor(q/2) and the elementary lower bound of q edits. -/
theorem walsh_block_count (hK : ringChar K ≠ 2) (A : Matrix (Bits n) (Bits n) K)
    {q : ℕ} (hr : A.rank + q ≤ 2^n) :
    2^n*q + q^2 / 4 ≤ 2^n * edits (walsh n K) A := by
  have hs := walsh_rank_drop hK A hr
  have h := cut_bound hK A hr (u := q / 2) (by omega) (by omega)
  have split : q^2 / 4 + (q/2)*(q/2) ≤ (q/2)*q := by
    have hv : q = 2*(q/2) ∨ q = 2*(q/2)+1 := by omega
    have bound : q^2 + 4*((q/2)*(q/2)) ≤ 4*((q/2)*q)+1 := by
      rcases hv with he | he <;>
        nlinarith only [congrArg (fun x : ℕ => x^2) he,
          congrArg (fun x : ℕ => (q/2)*x) he]
    omega
  have := Nat.mul_le_mul_left (q/2) hs
  omega

#print axioms walsh_rank_drop
#print axioms walsh_block_count
end
end RectangleRigidity
