import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Absorb the polynomial prefactor of Theorem 5.4 in half its exponent. -/
namespace RectangleRigidity.HighAsymptotic
open Filter Real

private theorem log_bound {t : ℝ} (ht : 0 < t) :
    logb 2 (t^2) ≤ 8*√t := by
  have h₁ : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [one_div, Real.log_inv] at h
    linarith
  have h₂ : logb 2 (√t) ≤ 2*√t := by
    rw [← Real.log_div_log, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht),
      mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg t)]
  have hid : t^2 = (√t)^4 := by rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt ht.le]
  rw [hid, Real.logb_pow]
  push_cast
  linarith

/-- Absorb the fixed and linear factors in the size of the spanning family. -/
private theorem log_budget {t C c z : ℝ} (ht : 0 < t) (hC : 0 < C) (hc : 0 < c)
    (ht₁ : (16/c)^2 ≤ t) (ht₂ : 2*logb 2 C/c ≤ t)
    (hz : z = (2:ℝ)^(c*t)) :
    logb 2 (C * t^2 * z) ≤ 2*c*t := by
  have h : 16 ≤ √t*c := (div_le_iff₀ hc).mp (Real.le_sqrt_of_sq_le ht₁)
  have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg t)
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt ht.le] at h'
  rw [hz, Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul hC.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
  linarith only [h', log_bound ht, (div_le_iff₀ hc).mp ht₂]

/-- With x = log₂(4/ε), one may take c = ε/(32√x) exactly as in Theorem 1.3. -/
theorem absorb {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, 16*x ≤ (n:ℝ) ∧
      (2:ℝ)^n * (2:ℝ)^((ε/(32*√x))*√n) ≤
      ε^2*(2:ℝ)^n/(32*n) * (2:ℝ)^((ε/16)*√((n:ℝ)/x)) := by
  let c := ε/(32*√x)
  let C := 32/ε^2
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; positivity
  let t₀ := max ((16/c)^2) (2*logb 2 C/c)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (16*x) (t₀^2))
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with n hn hn'
  have h := hm.le.trans (Nat.cast_le.mpr hn)
  refine ⟨(le_max_left _ _).trans h,?_⟩
  have ht : t₀ ≤ √n := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans h)
  have hlog := log_budget (show 0 < √(n:ℝ) by positivity) hC hc
    ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht) rfl
  rw [Real.sq_sqrt (Nat.cast_nonneg _),
    Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)] at hlog
  have hpow : 2*c*√n = ε/16*√((n:ℝ)/x) := by
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
    unfold c
    ring
  rw [hpow] at hlog
  refine le_trans (b := ε^2*(2:ℝ)^n/(32*n)*(C*n*(2:ℝ)^(c*√n))) ?_
    (mul_le_mul_of_nonneg_left hlog (by positivity))
  unfold C c
  exact le_of_eq (by field_simp)

#print axioms absorb
end RectangleRigidity.HighAsymptotic
