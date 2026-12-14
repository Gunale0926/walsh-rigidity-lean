import FixedTable
import HighAsymptotic
import HighDrop
import TensorCriterion

/-! Theorems 1.3 and 1.6 and both explicit bounds of Proposition 6.2. -/
namespace RectangleRigidity
open Matrix Filter Real
noncomputable section
variable {K : Type} [Field K]

/-- Proposition 6.2, first inequality, at one eighth of full rank. -/
theorem walsh_eighth (hK : ringChar K ≠ 2) {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Bits n) (Bits n) K) (hr : (A.rank:ℝ) ≤ (1/8:ℝ)*(2:ℝ)^n) :
    (2:ℝ)^n * (2:ℝ)^(√n/32) < (edits (walsh n K) A : ℝ) :=
  walsh_eighth_of_budget hK (tensor_budget hK) hn A hr

/-- Proposition 6.2, second inequality, at one quarter of full rank. -/
theorem walsh_quarter (hK : ringChar K ≠ 2) {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Bits n) (Bits n) K) (hr : (A.rank:ℝ) ≤ (1/4:ℝ)*(2:ℝ)^n) :
    (2:ℝ)^n * (2:ℝ)^(√n/1024) < (edits (walsh n K) A : ℝ) :=
  walsh_quarter_of_budget hK (tensor_budget hK) hn A hr

/-- Lower bound in Theorem 1.3. The upper bound is walsh_half_upper. -/
theorem walsh_below_half (hK : ringChar K ≠ 2) {α : ℝ} (ha : 0 < α) (ha' : α < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Matrix (Bits n) (Bits n) K,
      (A.rank:ℝ) ≤ α*(2:ℝ)^n →
      (2:ℝ)^n * (2:ℝ)^(c*√n) < (edits (walsh n K) A : ℝ) := by
  let ε := 1-2*α
  let x := logb 2 (4/ε)
  have hε : 0 < ε := by unfold ε; linarith
  have hε' : ε < 1 := by unfold ε; linarith
  have hx : 0 < x := Real.logb_pos (by norm_num)
    ((one_lt_div hε).mpr (by linarith))
  refine ⟨ε/(32*√x),by positivity,?_⟩
  filter_upwards [HighAsymptotic.absorb hε hx, eventually_gt_atTop 0] with n ht hn
  intro A hr
  have hc : (Fintype.card (Bits n) : ℝ) = (2:ℝ)^n := by simp [Bits,ZMod.card]
  have hm : logb 2 (Fintype.card (Bits n):ℝ) = n := by
    rw [hc,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
  have h := fixed_table (WalshAnyField.cube_admissible hK hn)
    (WalshAnyField.walshEquiv hK hn) hm hε hε' ht.1 A
    (by rwa [hc, show (1-ε)/2 = α by unfold ε; ring])
  rw [hc, WalshAnyField.character_table_eq_walsh] at h
  exact ht.2.trans_lt h

/-- Lower bound in Theorem 1.6 with a real rank-drop parameter. -/
theorem walsh_linear_rigidity (hK : ringChar K ≠ 2) {n : ℕ} {d : ℝ}
    (hn : 3 ≤ n) (hd : 2 ≤ d) (hdn : d ≤ n) (A : Matrix (Bits n) (Bits n) K)
    (hr : (A.rank:ℝ) ≤ (2:ℝ)^((n:ℝ)-d)) :
    max (√(n*d)/2048) (√(d*(2*n-d)) - √(8*√2*n)) ≤
      logb 2 ((edits (walsh n K) A : ℝ)/(2:ℝ)^n) :=
  walsh_high_drop hK (tensor_budget hK) hn hd hdn A hr

#print axioms walsh_eighth
#print axioms walsh_quarter
#print axioms walsh_below_half
#print axioms walsh_half_upper
#print axioms walsh_linear_rigidity
#print axioms walsh_drop_relative
end
end RectangleRigidity
