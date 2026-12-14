import WalshSymAction
import PauliLiftColumns

/-! The sparse factorization from the Fourier symmetries in Section 5. -/
namespace RectangleRigidity
noncomputable section
open scoped Classical
open PauliLift
variable {K : Type} [Field K] {n D ℓ : ℕ}

namespace WalshSym

/-- The conjugate action exchanges the shift and sign coordinates. -/
def companion (K : Type) [Field K] (p : Bits n × Bits n) : Module.End K (Bits n → K) :=
  walsh n K p.1 p.2 • (shiftSign K p.swap).toLinearMap

theorem intertwine (p : Bits n × Bits n) (v : Bits n → K) :
    (walsh n K).mulVecLin (shiftSign K p v) = companion K p ((walsh n K).mulVecLin v) := by
  funext x
  change (∑ y, walsh n K x y * (walsh n K y p.2 * v (y+p.1))) =
    walsh n K p.1 p.2 * (walsh n K x p.1 * ∑ y, walsh n K (x+p.2) y * v y)
  rw [Finset.mul_sum, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addRight p.1)
  intro y
  change _ = walsh n K x (y+p.1) * (walsh n K (y+p.1) p.2 * v (y+p.1+p.1))
  rw [shift_cancel, add_left, add_left, add_right, symm K p.2 y]
  ring

private theorem weight_companion (p : Bits n × Bits n) (v : Bits n → K) :
    weight (companion K p v) ≤ weight v := by
  refine (weight_smul _ (shiftSign K p.swap v)).trans ?_
  apply Finset.card_le_card_of_injOn (Equiv.addRight p.2) _ (Equiv.addRight p.2).injective.injOn
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  exact right_ne_zero_of_mul (show walsh n K x p.1 * v (x+p.2) ≠ 0 from
    (Finset.mem_filter.mp hx).2)

/-- On the kernel of A the difference QE − EP agrees with AP.
    Each summand has at most D nonzeros in every column. -/
theorem sparse_step (A : Matrix (Bits n) (Bits n) K)
    (hD : ∀ j, weight ((walsh n K - A).col j) ≤ D) (p : Bits n × Bits n) :
    ∃ J : Module.End K (Bits n → K),
      (∀ w ∈ LinearMap.ker A.mulVecLin, J w = A.mulVecLin (shiftSign K p w)) ∧
      ∀ j, weight (J (Pi.single j 1)) ≤ 2*D := by
  let E := walsh n K - A
  let J := (companion K p).comp E.mulVecLin - E.mulVecLin.comp (shiftSign K p).toLinearMap
  have he (v : Bits n → K) : E.mulVecLin v = (walsh n K).mulVecLin v - A.mulVecLin v :=
    Matrix.sub_mulVec _ _ _
  refine ⟨J,?_,?_⟩
  · intro w hw
    change companion K p (E.mulVecLin w) - E.mulVecLin (shiftSign K p w) = _
    rw [he, LinearMap.mem_ker.mp hw, sub_zero, ← intertwine, he, sub_sub_cancel]
  · intro j
    change weight (companion K p (E.mulVecLin (Pi.single j 1)) -
      E.mulVecLin (shiftSign K p (Pi.single j 1))) ≤ _
    rw [shiftSign_single, map_smul, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one, sub_eq_add_neg, ← neg_smul, two_mul]
    exact (weight_add _ _).trans (add_le_add
      ((weight_companion _ _).trans (hD _)) ((weight_smul _ _).trans (hD _)))

end WalshSym

/-- Over an infinite field of characteristic different from two, ℓ translated
    restrictions suffice when the remaining dimension bound is below one.
    Only a column bound on the error is needed for this direction. -/
theorem walsh_sparse_columns [Infinite K] (hK : ringChar K ≠ 2)
    (A : Matrix (Bits n) (Bits n) K)
    (hD : ∀ j, (Finset.univ.filter fun i => (walsh n K - A) i j ≠ 0).card ≤ D)
    (hℓ : (A.rank : ℝ) * (2*A.rank / (2:ℝ)^n)^ℓ < 1) :
    ∃ (X : Matrix (Bits n) (Fin (2*A.rank)) K)
      (C : Matrix (Fin (2*A.rank)) (Bits n) K), A = X * C ∧
        ∀ j, (Finset.univ.filter fun i => X i j ≠ 0).card ≤ 2*ℓ*D := by
  have hc : (Fintype.card (Bits n) : ℝ) = (2:ℝ)^n := by simp [Bits, ZMod.card]
  exact PauliLift.sparse_columns A (WalshSym.shiftSign K) (WalshSym.irreducible hK n)
    WalshSym.permutes (WalshSym.sparse_step A hD) (ℓ := ℓ) (by rw [hc]; exact hℓ)

#print axioms WalshSym.intertwine
#print axioms walsh_sparse_columns
end
end RectangleRigidity
