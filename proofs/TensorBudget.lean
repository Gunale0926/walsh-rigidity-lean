import TensorNumerics
import MatrixRigidity

/-! The tensor-cover estimate needed to pass from the scalar test to matrix rigidity. -/
namespace RectangleRigidity

def TensorBudget (K : Type) [Field K] : Prop :=
  ∀ {n : ℕ} {α c b L : ℝ}, 0 < n → 0 < α → α + 2/(2:ℝ)^b < 1 → 0 < L →
    TensorNumbers n α c b L → ∀ A : Matrix (Bits n) (Bits n) K,
    (A.rank : ℝ) ≤ α*(2:ℝ)^n →
    (2:ℝ)^n * (2:ℝ)^(c*Real.sqrt n) < (edits (walsh n K) A : ℝ)

#print axioms TensorBudget
end RectangleRigidity
