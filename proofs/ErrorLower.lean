import ErrorLowerSmall
import ErrorLowerAmplify

/-! The uniform lower bound of Theorem 1.5 for ordinary ternary matrix rank. -/
namespace RectangleRigidity.ErrorLower
open Filter Formula Real WalshAnyField

/-- Choose an odd number of votes depending only on the fixed error gap. -/
private theorem votes {ε₀ : ℝ} (h₁ : ε₀ < 1/2) :
    ∃ k : ℕ, Odd k ∧ exp (-2*(1/2-ε₀)^2)^k < 1/512 := by
  have hlt : exp (-2*(1/2-ε₀)^2) < 1 := by
    rw [exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hlt
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/512 by norm_num))).exists
  exact ⟨2*j+1,⟨j,rfl⟩,lt_of_le_of_lt
    (pow_le_pow_of_le_one (exp_pos _).le hlt.le (by omega)) hj⟩

/-- For n ≥ 100, one majority and Theorem 1.1 give the strict inequality
    2^√n < (1+R)^k where R = r+1+r². -/
theorem amplified_rank {ε₀ : ℝ} (h₁ : ε₀ < 1/2)
    {k : ℕ} (hk : exp (-2*(1/2-ε₀)^2)^k < 1/512)
    {n : ℕ} (hn : 100 ≤ n) (A : Table n)
    (he : (edits (walsh n F) A : ℝ) ≤ ε₀ * (4:ℝ)^n) :
    (2:ℝ)^(√n) < (1+((A.rank:ℝ)+1+(A.rank:ℝ)^2))^k := by
  obtain ⟨d,hd⟩ := select_trial A he h₁ hk.le
  by_contra! h
  have hb : ((trial A d).rank:ℝ) ≤ (2:ℝ)^(√n) :=
    le_trans (by exact_mod_cast trial_rank A d) h
  have hlow := walsh_all_fields (by rw [ZMod.ringChar_zmod_n]; decide) hn (trial A d) hb
  have hl : (4:ℝ)^n < 512 * (edits (walsh n F) (trial A d) : ℝ) := by exact_mod_cast hlow
  linarith only [hl,hd]

/-- A rank exponent of √n/(4k) would contradict the amplified bound. -/
theorem fixed_error {ε₀ : ℝ} (h₁ : ε₀ < 1/2)
    {k : ℕ} (hodd : Odd k) (hk : exp (-2*(1/2-ε₀)^2)^k < 1/512)
    {n : ℕ} (hn : 100 ≤ n) (hn' : (4*(k:ℝ))^2 ≤ n)
    (A : Table n) (he : (edits (walsh n F) A : ℝ) ≤ ε₀ * (4:ℝ)^n) :
    √n / (4*k) < logb 2 A.rank := by
  have hk₀ : 0 < k := hodd.pos
  let b := √n / (4*(k:ℝ))
  have hb : 1 ≤ b := (one_le_div (by positivity)).mpr (Real.le_sqrt_of_sq_le hn')
  have hr : (2:ℝ)^b < (A.rank : ℝ) := by
    by_contra! h
    have ht : (2:ℝ) ≤ (2:ℝ)^b := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb
    have hc : 1+((A.rank:ℝ)+1+(A.rank:ℝ)^2) ≤ (2:ℝ)^(4*b) := by
      calc
        _ ≤ 4*((2:ℝ)^b)^2 := by
          nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) h 2]
        _ = (2:ℝ)^(2+2*b) := by
          rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), mul_comm (2:ℝ) b,
            Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
          norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have huw := pow_le_pow_left₀ (by positivity) hc k
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show 4*b*(k:ℝ) = √n by unfold b; field_simp] at huw
    exact not_lt_of_ge huw (amplified_rank h₁ hk hn A he)
  exact (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ)<2)
    (lt_trans (by positivity) hr)).mpr hr

/-- The constant and the threshold depend only on ε₀. The conclusion holds
    for every approximation A, in particular for one of minimum rank. -/
theorem rank_lower {ε₀ : ℝ} (h₁ : ε₀ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ A : Matrix (Bits n) (Bits n) (ZMod 3),
        (edits (walsh n (ZMod 3)) A : ℝ) ≤ ε * (4:ℝ)^n →
        c * min (n:ℝ) (√(n * logb 2 (1/ε))) ≤ logb 2 A.rank := by
  by_cases h₀ : 0 < ε₀
  · obtain ⟨k,hodd,hk⟩ := votes h₁
    have hk₀ : 0 < k := hodd.pos
    let c : ℝ := min (1/10) (1/(3*(4*(k:ℝ))))
    have hc : 0 < c := by unfold c; positivity
    refine ⟨c,hc,?_⟩
    filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop ((4*k)^2)] with n hn hn'
    intro ε hε hε' A he
    by_cases hs : 9 ≤ logb 2 (1/ε)
    · apply le_trans _ (small_error (by rw [ZMod.ringChar_zmod_n]; decide) hn hε hs A he).le
      rw [div_eq_inv_mul _ 10]
      exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using
        (show c ≤ 1/10 from min_le_left _ _))
        (le_min (Nat.cast_nonneg n) (Real.sqrt_nonneg _))
    · have hE := he.trans (mul_le_mul_of_nonneg_right hε' (by positivity))
      have hfix := fixed_error h₁ hodd hk hn (by exact_mod_cast hn') A hE
      have hs' : √(logb 2 (1/ε)) ≤ 3 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      apply le_trans _ hfix.le
      calc
        _ ≤ c * √(n * logb 2 (1/ε)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
        _ ≤ (1/(3*(4*(k:ℝ)))) * (√n * 3) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n)]
          exact mul_le_mul (min_le_right _ _) (mul_le_mul_of_nonneg_left hs'
            (Real.sqrt_nonneg _)) (by positivity) (by positivity)
        _ = √n / (4*k) := by field_simp
  · refine ⟨1, by norm_num, Eventually.of_forall ?_⟩
    intro n ε hε hε'
    exact (h₀ (hε.trans_le hε')).elim

#print axioms amplified_rank
#print axioms fixed_error
#print axioms rank_lower
end RectangleRigidity.ErrorLower
