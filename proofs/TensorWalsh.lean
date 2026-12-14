import WalshSym
import OAI.LinearAlgebra.SpectralBooks.KroneckerRank

/-! Tensor powers for Lemma 6.1. Concatenating bits identifies independent
    translations and modulations with the Pauli action on the larger cube.
    We index positive tensor powers by p + 1. -/
namespace RectangleRigidity.TensorCover
open Matrix PauliLift WalshSym OAI.LinearAlgebra.SpectralBooks
open scoped Classical Kronecker
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}
abbrev Square (n : ℕ) (K : Type) := Matrix (Bits n) (Bits n) K

def split (m n : ℕ) : Bits (m+n) ≃ Bits m × Bits n :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def join (A : Square m K) (B : Square n K) : Square (m+n) K :=
  (A ⊗ₖ B).submatrix (split m n) (split m n)

theorem join_mul (A B : Square m K) (C D : Square n K) :
    join (A*B) (C*D) = join A C * join B D := by
  unfold join
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

theorem join_rank (A : Square m K) (B : Square n K) :
    (join A B).rank = A.rank*B.rank := by
  rw [join, Matrix.rank_submatrix,rank_kronecker]

theorem join_weight {A : Square m K} {B : Square n K} {d e : ℕ}
    (ha : ∀ j, weight (A.col j) ≤ d) (hb : ∀ j, weight (B.col j) ≤ e)
    (j : Bits (m+n)) : weight ((join A B).col j) ≤ d*e := by
  let x := (split m n j).1
  let y := (split m n j).2
  let S := Finset.univ.filter fun i => A i x ≠ 0
  let T := Finset.univ.filter fun i => B i y ≠ 0
  refine le_trans (b := (S ×ˢ T).card) ?_
    ((Finset.card_product S T).le.trans (Nat.mul_le_mul (ha x) (hb y)))
  apply Finset.card_le_card_of_injOn (split m n) _ (split m n).injective.injOn
  intro i hi
  have h : A (split m n i).1 x * B (split m n i).2 y ≠ 0 :=
    (Finset.mem_filter.mp hi).2
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,left_ne_zero_of_mul h⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,right_ne_zero_of_mul h⟩⟩

private theorem split_sign (x y : Bits (m+n)) :
    walsh (m+n) K x y =
    walsh m K (split m n x).1 (split m n y).1 *
    walsh n K (split m n x).2 (split m n y).2 := by
  let s : ZMod 2 → K := fun i => if i = 0 then 1 else -1
  have hs (i j : ZMod 2) : s (i+j) = s i * s j := by
    have cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl <;>
      simp [s, show (1:ZMod 2)+1=0 by decide]
  change s (∑ i, x i * y i) = _
  rw [← finSumFinEquiv.sum_comp (fun i => x i * y i), Fintype.sum_sum_type, hs]
  rfl

def action (K : Type) [Field K] (p : Bits n × Bits n) : Square n K :=
  LinearMap.toMatrix' (shiftSign K p).toLinearMap

theorem action_apply (p : Bits n × Bits n) :
    (action K p).mulVecLin = (shiftSign K p).toLinearMap := by
  rw [action,← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']

private theorem action_entry (p : Bits n × Bits n) (i j : Bits n) :
    action K p i j = walsh n K i p.2 * (if i+p.1 = j then 1 else 0) := by
  simp [action,LinearMap.toMatrix'_apply,shiftSign_apply,Pi.single_apply]

theorem split_action (p : Bits (m+n) × Bits (m+n)) :
    action K p = join
      (action K ((split m n p.1).1,(split m n p.2).1))
      (action K ((split m n p.1).2,(split m n p.2).2)) := by
  ext i j
  have h : i+p.1 = j ↔ (split m n i).1+(split m n p.1).1=(split m n j).1 ∧
      (split m n i).2+(split m n p.1).2=(split m n j).2 := by
    rw [← (split m n).injective.eq_iff (a:=i+p.1) (b:=j), Prod.ext_iff]
    rfl
  rw [action_entry, split_sign]
  change _ = action K _ (split m n i).1 (split m n j).1 *
    action K _ (split m n i).2 (split m n j).2
  rw [action_entry,action_entry]
  simp only [h,ite_and]
  split_ifs <;> simp

def width (n : ℕ) : ℕ → ℕ
  | 0 => n
  | p+1 => width n p + n

theorem width_eq (n p : ℕ) : width n p = n*(p+1) := by
  induction p with
  | zero => simp [width]
  | succ p ih => rw [width, ih, Nat.mul_succ n (p+1)]

def power (A : Square n K) : (p : ℕ) → Square (width n p) K
  | 0 => A
  | p+1 => join (power A p) A

theorem power_rank (A : Square n K) (p : ℕ) : (power A p).rank = A.rank^(p+1) := by
  induction p with
  | zero => exact (pow_one _).symm
  | succ p ih =>
    change (join (power A p) A).rank = _
    rw [join_rank, ih, pow_succ _ (p+1)]

theorem power_transpose (A : Square n K) (p : ℕ) :
    power Aᵀ p = (power A p)ᵀ := by
  induction p with
  | zero => rfl
  | succ p ih => rw [power, power, ih]; rfl

#print axioms split_action
#print axioms power_rank
end
end RectangleRigidity.TensorCover
