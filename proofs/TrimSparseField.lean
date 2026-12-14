import MatrixRigidity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Algebra

/-! Scalar extension preserves rank and the exact set of errors. -/
namespace RectangleRigidity
noncomputable section
open scoped Classical
open LinearMap
variable {K L : Type} [Field K] [Field L]

/-- Both rank inequalities survive scalar extension. A column basis gives
    an upper factorization and a left inverse for the matching lower bound. -/
theorem rank_over_field {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : K →+* L) (A : Matrix ι κ K) : (A.map f).rank = A.rank := by
  obtain ⟨J, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  let : Fintype J := Fintype.ofInjective a ha
  let U := A.submatrix _root_.id a
  have hc : Fintype.card J = A.rank := by
    rw [← finrank_span_eq_card hli, hspan, ← Matrix.rank_eq_finrank_span_cols]
  have hr : range U.mulVecLin = range A.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    exact hspan
  have hcol (j : κ) : A.col j ∈ range U.mulVecLin := by
    rw [hr]
    exact ⟨Pi.single j 1, A.mulVec_single_one j⟩
  choose c h using (fun j => LinearMap.mem_range.mp (hcol j))
  let V : Matrix J κ K := Matrix.of fun i j => c j i
  have hf : U * V = A := by
    ext i j
    exact congrFun (h j) i
  have hk : ker U.mulVecLin = ⊥ := by
    have hdim := U.mulVecLin.finrank_range_add_finrank_ker
    rw [hr, Module.finrank_pi, hc] at hdim
    apply Submodule.finrank_eq_zero.mp
    exact Nat.add_left_cancel (hdim.trans (Nat.add_zero _).symm)
  obtain ⟨g, hg⟩ := U.mulVecLin.exists_leftInverse_of_injective hk
  have inv : LinearMap.toMatrix' g * U = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hg
  apply le_antisymm
  · have hmap : (U.map f) * (V.map f) = A.map f := by rw [← Matrix.map_mul, hf]
    rw [← hmap]
    exact (Matrix.rank_mul_le_left _ _).trans ((U.map f).rank_le_card_width.trans_eq hc)
  · have hinv : (LinearMap.toMatrix' g).map f * U.map f = 1 := by
      rw [← Matrix.map_mul, inv, Matrix.map_one _ (map_zero f) (map_one f)]
    have hle := Matrix.rank_mul_le_right ((LinearMap.toMatrix' g).map f) (U.map f)
    rw [hinv, Matrix.rank_one, hc] at hle
    exact hle.trans ((A.map f).rank_submatrix_le _root_.id a)

theorem walsh_extend_field {n : ℕ} (f : K →+* L) (A : Matrix (Bits n) (Bits n) K) :
    (A.map f).rank = A.rank ∧ edits (walsh n L) (A.map f) = edits (walsh n K) A := by
  refine ⟨rank_over_field f A, ?_⟩
  have h (x y : Bits n) : walsh n L x y = f (walsh n K x y) := by
    simp only [walsh, Matrix.of_apply]
    split <;> simp
  simp only [edits, h, Matrix.map_apply, ne_eq, f.injective.eq_iff]

theorem walsh_algebraic_closure {n : ℕ} (A : Matrix (Bits n) (Bits n) K) :
    ∃ B : Matrix (Bits n) (Bits n) (AlgebraicClosure K),
      B.rank = A.rank ∧ edits (walsh n (AlgebraicClosure K)) B = edits (walsh n K) A :=
  ⟨_, walsh_extend_field (algebraMap K (AlgebraicClosure K)) A⟩

theorem closure_char_ne_two (hK : ringChar K ≠ 2) :
    ringChar (AlgebraicClosure K) ≠ 2 := by
  rwa [← Algebra.ringChar_eq K (AlgebraicClosure K)]

#print axioms rank_over_field
#print axioms walsh_extend_field
#print axioms walsh_algebraic_closure
#print axioms closure_char_ne_two
end
end RectangleRigidity
