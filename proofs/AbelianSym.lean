import AbelianSymAction
import PauliLiftColumns

/-! The conjugate output action and the resulting sparse column families. -/
namespace RectangleRigidity.AbelianSym.Pairing
noncomputable section
open scoped Classical
open PauliLift
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {F : Matrix ι ι K} (H : Pairing F) {D ℓ : ℕ}

/-- The output action uses the row shift, scaled by a nonzero diagonal. -/
def companion (p : ι × ι) : Module.End K (ι → K) where
  toFun f x := (F x p.1 * F p.2 p.1)⁻¹ * f (H.row.move p.2 x)
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

theorem intertwine (p : ι × ι) (v : ι → K) :
    F.mulVecLin (H.act p v) = H.companion p (F.mulVecLin v) := by
  funext x
  change (∑ y, F x y * (F p.2 y * v (H.col.move p.1 y))) =
    (F x p.1 * F p.2 p.1)⁻¹ * ∑ y, F (H.row.move p.2 x) y * v y
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (H.col.move p.1)
  intro y
  rw [H.rows, H.cols, H.cols]
  have ha := H.nz x p.1
  have hb := H.nz p.2 p.1
  field_simp

private theorem weight_companion (p : ι × ι) (v : ι → K) :
    weight (H.companion p v) ≤ weight v := by
  apply Finset.card_le_card_of_injOn (H.row.move p.2) _ (H.row.move p.2).injective.injOn
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  exact right_ne_zero_of_mul (show (F x p.1 * F p.2 p.1)⁻¹ * v (H.row.move p.2 x) ≠ 0 from
    (Finset.mem_filter.mp hx).2)

/-- On the kernel of A the difference QE − EP agrees with AP.
    Each summand has at most D nonzeros in every column. -/
theorem sparse_step (A : Matrix (ι) (ι) K)
    (hD : ∀ j, weight ((F - A).col j) ≤ D) (p : ι × ι) :
    ∃ J : Module.End K (ι → K),
      (∀ w ∈ LinearMap.ker A.mulVecLin, J w = A.mulVecLin (H.act p w)) ∧
      ∀ j, weight (J (Pi.single j 1)) ≤ 2*D := by
  let E := F - A
  let J := (H.companion p).comp E.mulVecLin - E.mulVecLin.comp (H.act p).toLinearMap
  have he (v : ι → K) : E.mulVecLin v = F.mulVecLin v - A.mulVecLin v :=
    Matrix.sub_mulVec _ _ _
  refine ⟨J,?_,?_⟩
  · intro w hw
    change H.companion p (E.mulVecLin w) - E.mulVecLin (H.act p w) = _
    rw [he, LinearMap.mem_ker.mp hw, sub_zero, ← H.intertwine, he, sub_sub_cancel]
  · intro j
    change weight (H.companion p (E.mulVecLin (Pi.single j 1)) -
      E.mulVecLin (H.act p (Pi.single j 1))) ≤ _
    rw [H.act_single, map_smul, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one, sub_eq_add_neg, ← neg_smul, two_mul]
    exact (weight_add _ _).trans (add_le_add
      ((H.weight_companion _ _).trans (hD _)) ((weight_smul _ _).trans (hD _)))

include H in
theorem sparse_columns [Infinite K] [Nonempty ι] (A : Matrix ι ι K)
    (hD : ∀ j, (Finset.univ.filter fun i => (F - A) i j ≠ 0).card ≤ D)
    (hℓ : (A.rank : ℝ) * (2*A.rank / (Fintype.card ι : ℝ))^ℓ < 1) :
    ∃ (X : Matrix ι (Fin (2*A.rank)) K)
      (C : Matrix (Fin (2*A.rank)) ι K), A = X * C ∧
        ∀ j, (Finset.univ.filter fun i => X i j ≠ 0).card ≤ 2*ℓ*D :=
  PauliLift.sparse_columns A H.act H.irreducible H.permutes (H.sparse_step A hD) hℓ

#print axioms intertwine
#print axioms sparse_columns
end
end RectangleRigidity.AbelianSym.Pairing
