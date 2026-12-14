import HalfUpper

/-! Rank of arbitrary Walsh submatrices, over any field of odd or zero characteristic. -/
namespace RectangleRigidity
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} {K : Type} [Field K]

private theorem translate_column (x y g : Bits n) :
    walsh n K x g * walsh n K x (y + g) = walsh n K x y := by
  let sign : ZMod 2 → K := fun t => if t = 0 then 1 else -1
  have h (a b : ZMod 2) : sign b * sign (a+b) = sign a := by
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
      simp [sign, show (1:ZMod 2)+1 = 0 by decide]
  change sign _ * sign (∑ i, x i * (y i + g i)) = sign _
  simp only [mul_add, sum_add_distrib, h]

private theorem walsh_rows (hK : ringChar K ≠ 2) (R : Finset (Bits n)) :
    ((walsh n K).submatrix ((↑) : R → Bits n) id).rank = R.card := by
  let f : R → Bits n := Subtype.val
  let M := (walsh n K).submatrix f id
  let N := (walsh n K).submatrix id f
  have h : M * N = (2:K)^n • (1 : Matrix R R K) := by
    change ((walsh n K).submatrix f (Equiv.refl _)) *
      ((walsh n K).submatrix (Equiv.refl _) f) = _
    rw [Matrix.submatrix_mul_equiv, walsh_square, Matrix.submatrix_smul,
      Pi.smul_apply, Pi.smul_apply, Matrix.submatrix_one _ (Subtype.val_injective)]
  have h2 : (2 : K)^n ≠ 0 := pow_ne_zero _ (Ring.two_ne_zero hK)
  have hr := Matrix.rank_mul_le_left M N
  rw [h, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h2),
    Matrix.rank_one, Fintype.card_coe] at hr
  exact le_antisymm (M.rank_le_card_height.trans_eq (Fintype.card_coe _)) hr

/-- Translate a column basis of the rows R. Each translate remains independent
    after an invertible row scaling, and meets C in an average of |R||C|/2ⁿ columns. -/
theorem walsh_submatrix_rank (hK : ringChar K ≠ 2) (R C : Finset (Bits n)) :
    R.card * C.card ≤ 2^n *
      ((walsh n K).submatrix ((↑) : R → Bits n) ((↑) : C → Bits n)).rank := by
  let M := (walsh n K).submatrix ((↑) : R → Bits n) id
  let N := (walsh n K).submatrix ((↑) : R → Bits n) ((↑) : C → Bits n)
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' K M.col
  let : Fintype ι := Fintype.ofInjective a ha
  have hcard : Fintype.card ι = R.card := by
    rw [← finrank_span_eq_card hli, hspan, ← Matrix.rank_eq_finrank_span_cols]
    exact walsh_rows hK R
  let I (g : Bits n) := univ.filter fun i : ι => a i + g ∈ C
  have step (g : Bits n) : (I g).card ≤ N.rank := by
    let f : I g → C := fun i => ⟨a i.val + g, (mem_filter.mp i.property).2⟩
    let D := Matrix.diagonal (fun x : R => walsh n K x.val g)
    let B := M.submatrix id (fun i : I g => a i.val)
    have fac : D * N.submatrix id f = B := by
      ext x i
      rw [Matrix.diagonal_mul]
      exact translate_column x.val (a i.val) g
    have hr : B.rank = (I g).card := by
      have hbi : LinearIndependent K B.col := hli.comp _ Subtype.val_injective
      rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hbi, Fintype.card_coe]
    rw [← hr, ← fac]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_submatrix_le _ _ _)
  have avg : ∑ g, (I g).card = R.card * C.card := by
    simp only [I, card_filter]
    rw [sum_comm]
    have count (i : ι) : (∑ g : Bits n, if a i + g ∈ C then 1 else 0 : ℕ) = C.card := by
      refine (Equiv.sum_comp (Equiv.addLeft (a i)) (fun g => if g ∈ C then (1:ℕ) else 0)).trans ?_
      simp
    simp only [count, sum_const, card_univ, hcard, smul_eq_mul]
  rw [← avg]
  simpa [Bits, ZMod.card] using sum_le_sum (s := univ) (fun g _ => step g)

#print axioms walsh_submatrix_rank

end
end RectangleRigidity
