import WalshAnyField

/-! The fixed-exponent lower bound of Theorem 1.2, with its explicit error term. -/
namespace RectangleRigidity.WalshAnyField
open Filter Real

/-- For every fixed rank exponent strictly between zero and one, the finite
    curve eventually gives a lower bound on the untruncated number of edits. -/
theorem walsh_polynomial_rank {K : Type} [Field K] (hK : ringChar K ≠ 2)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Matrix (Bits n) (Bits n) K,
      (A.rank : ℝ) ≤ (2:ℝ)^((n:ℝ)*α) →
      (2:ℝ)^((n:ℝ)*(1 + √(1-α^2) - √(8*√2/n))) ≤ (edits (walsh n K) A : ℝ) := by
  have hd : 0 < 1 - α^2 := by nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (8*√2 / (1-α^2))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn₁
  intro A hrank
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn₁)
  have hgap : √(8*√2/n) < √(1-α^2) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [div_lt_iff₀ hn₀, mul_comm (1-α^2) (n:ℝ)]
    exact (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
  -- The curve at q = 0 first rules out every approximation with at most 2^n edits.
  let s : ℝ := edits (walsh n K) A
  have hs : (2:ℝ)^(n:ℝ) < s := by
    by_contra! h
    have hzero := (walsh_curve hK hn₁ hα.le (q := 0) le_rfl A hrank
      (by simpa only [add_zero, mul_one] using h)).1
    exact (not_le.mpr (sub_pos.mpr hgap)) hzero
  have hs₀ : 0 < s := lt_trans (by positivity) hs
  have hlog {x : ℝ} : x ≤ Real.logb 2 s ↔ (2:ℝ)^x ≤ s :=
    Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hs₀
  let q := Real.logb 2 s / n - 1
  have hq : 0 ≤ q := sub_nonneg.mpr ((one_le_div hn₀).mpr (hlog.mpr hs.le))
  have he : (n:ℝ) * (1 + q) = Real.logb 2 s := by
    unfold q
    rw [add_sub_cancel, mul_div_cancel₀ _ hn₀.ne']
  have hs' : s ≤ (2:ℝ)^((n:ℝ)*(1+q)) :=
    (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hs₀).mp he.ge
  have hcurve := (walsh_curve hK hn₁ hα.le hq A hrank hs').1
  apply hlog.mp
  rw [← he]
  exact mul_le_mul_of_nonneg_left (by linarith only [hcurve]) hn₀.le

#print axioms walsh_polynomial_rank
end RectangleRigidity.WalshAnyField
