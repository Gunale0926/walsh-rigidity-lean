import WalshAnyField

/-! The small-error regime of the lower bound in Theorem 1.5. -/
namespace RectangleRigidity.ErrorLower
open Real WalshAnyField

/-- This part of the rank bound holds in every characteristic other than two. -/
theorem small_error {K : Type} [Field K] (hK : ringChar K ≠ 2)
    {n : ℕ} (hn : 100 ≤ n) {ε : ℝ} (hε : 0 < ε) (hs : 9 ≤ logb 2 (1/ε))
    (A : Matrix (Bits n) (Bits n) K)
    (he : (edits (walsh n K) A : ℝ) ≤ ε * (4:ℝ)^n) :
    min (n:ℝ) (√(n * logb 2 (1/ε))) / 10 < logb 2 A.rank := by
  let s := logb 2 (1/ε)
  let a := min (√s / 3) (√n / 10)
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hs' : 9 ≤ s := hs
  have hs₀ : 0 ≤ s := by linarith
  have ha : 1 ≤ a := by
    refine le_min ?_ ?_
    · have : 3 ≤ √s := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    · have : 10 ≤ √n := Real.le_sqrt_of_sq_le (by linarith)
      linarith
  have ha' : 10*a ≤ √n := by
    linarith only [show a ≤ √n/10 from min_le_right _ _]
  have hbudget : 9*a^2 ≤ s := by
    have h : a ≤ √s / 3 := min_le_left _ _
    nlinarith [Real.sq_sqrt hs₀]
  have hnot : (2:ℝ)^(a * √n) < (A.rank:ℝ) := by
    by_contra! hr
    apply not_le.mpr (walsh_tradeoff hK ha ha' A hr)
    refine he.trans ?_
    have hpow : (2:ℝ)^(2*(n:ℝ)) = 4^n := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hinv : (2:ℝ)^s = 1/ε :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    calc
      ε * (4:ℝ)^n = (2:ℝ)^(2*(n:ℝ) - s) := by
        rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), hpow, hinv]
        field_simp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hbudget])
  have hpos : 0 < (A.rank:ℝ) := lt_trans (by positivity) hnot
  apply lt_of_le_of_lt _ ((Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ)<2) hpos).mpr hnot)
  rw [Real.sqrt_mul (by positivity : 0 ≤ (n:ℝ))]
  change min (n:ℝ) (√n * √s) / 10 ≤ a * √n
  unfold a
  rw [min_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]
  apply le_min
  · have h := min_le_right (n:ℝ) (√n * √s)
    nlinarith only [h, mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (Real.sqrt_nonneg s)]
  · linarith only [min_le_left (n:ℝ) (√n * √s), Real.sq_sqrt (Nat.cast_nonneg n)]

#print axioms small_error
end RectangleRigidity.ErrorLower
