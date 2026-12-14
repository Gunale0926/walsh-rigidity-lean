import ErrorAndSparsity

namespace RectangleRigidity.NearHalf
open Filter Real ErrorUpper Asymptotics
open scoped Topology

theorem necessary {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n ∧ ε n < 1/2)
    (h : (fun n : ℕ => logb 2 (minRank n (ε n))) =o[atTop] (fun n : ℕ => √n)) :
    Tendsto ε atTop (𝓝 (1/2)) := by
  refine tendsto_order.mpr ⟨?_, fun b hb => Eventually.of_forall fun n => (hε n).2.trans hb⟩
  intro b hb
  by_cases hb₀ : 0 < b
  · obtain ⟨c,hc,hc'⟩ := walsh_rank_error hb₀ hb
    filter_upwards [hc', h.bound (show 0 < c/2 by positivity), eventually_ge_atTop 1] with n hl hu hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0:ℝ) < n := by linarith
    by_contra! hle
    have hlog : 1 ≤ logb 2 (1/ε n) := by
      apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2)
        (one_div_pos.mpr (hε n).1)).mpr
      rw [Real.rpow_one, le_div_iff₀ (hε n).1]
      linarith
    have hs : √n ≤ min (n:ℝ) (√(n * logb 2 (1/ε n))) := by
      apply le_min
      · exact Real.sqrt_le_iff.mpr ⟨hn₀.le, by nlinarith⟩
      exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hn₀.le hlog)
    have hh := (mul_le_mul_of_nonneg_left hs hc.le).trans (hl _ (hε n).1 hle).1
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hu
    linarith only [hh, hu, le_abs_self (logb 2 (minRank n (ε n))),
      mul_pos hc (Real.sqrt_pos.mpr hn₀)]
  · exact Eventually.of_forall fun n => (le_of_not_gt hb₀).trans_lt (hε n).1

#print axioms necessary
end RectangleRigidity.NearHalf
