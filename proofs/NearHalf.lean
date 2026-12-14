import NearHalfRate
import NearHalfNecessity

/-! Corollary 4.2 for the minimum ternary rank at a global edit budget. -/
namespace RectangleRigidity
open NearHalf Filter Real ErrorUpper Asymptotics Formula ErrorLower
open scoped Topology

private theorem exponent_bound (k : ℕ) {n : ℕ} {ε : ℝ}
    (hε : 1/2 - (1/2:ℝ)^k/2 ≤ ε) (A : Table n)
    (hr : (A.rank:ℝ) ≤ k * (2:ℝ)^(16384 * √((n:ℝ)/k)))
    (hs : (1/2:ℝ)^k * (4:ℝ)^n ≤ score A) :
    ‖logb 2 (minRank n ε)‖ ≤ 2*((k:ℝ) + 16384 * √((n:ℝ)/k)) := by
  obtain ⟨B,hB,hb⟩ := round_score A
  have hed : (edits (walsh n F) B : ℝ) ≤ ε * (4:ℝ)^n := by
    linarith only [hb, hs, mul_le_mul_of_nonneg_right hε (by positivity : (0:ℝ) ≤ 4^n)]
  have hm : (minRank n ε:ℝ) ≤ ((A.rank:ℝ)+1)^2 := by
    have h' : minRank n ε ≤ (A.rank+1)^2 := (minRank_le B hed).trans
      (hB.trans (by nlinarith))
    exact_mod_cast h'
  have hr' : (A.rank:ℝ)+1 ≤ (2:ℝ)^((k:ℝ) + 16384 * √((n:ℝ)/k)) := by
    have hp : (k:ℝ)+1 ≤ (2:ℝ)^k := by
      exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity))
    linarith only [hr, Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2)
      (by positivity : (0:ℝ) ≤ 16384 * √((n:ℝ)/k))]
  by_cases hz : minRank n ε = 0
  · rw [hz, Nat.cast_zero, Real.logb_zero, norm_zero]
    positivity
  have hp : (1:ℝ) ≤ minRank n ε := by exact_mod_cast Nat.pos_of_ne_zero hz
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.logb_nonneg (by norm_num) hp)]
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by linarith)).mpr
  rw [two_mul, Real.rpow_add (by norm_num : (0:ℝ)<2), ← sq]
  exact hm.trans (pow_le_pow_left₀ (by positivity) hr' _)

/-- For a fixed number of blocks the admissible error is eventually
    reached. Letting k grow makes the coefficient of √n arbitrarily small. -/
theorem near_half_sufficient {ε : ℕ → ℝ} (ht : Tendsto ε atTop (𝓝 (1/2))) :
    (fun n : ℕ => logb 2 (minRank n (ε n))) =o[atTop] (fun n : ℕ => √n) := by
  apply IsLittleO.of_bound
  intro c hc
  obtain ⟨k,hk⟩ := exists_nat_gt ((65536/c)^2)
  have hk₀ : 0 < k := by exact_mod_cast (lt_of_le_of_lt (sq_nonneg _) hk)
  have hroot : 65536/c ≤ √k := Real.le_sqrt_of_sq_le hk.le
  have hsmall : 16384 / √k ≤ c/4 :=
    (div_le_iff₀ (by positivity : 0 < √k)).mpr (by linarith only [(div_le_iff₀ hc).mp hroot])
  obtain ⟨N,hN⟩ := exists_nat_gt ((4*(k:ℝ)/c)^2)
  have hg : 1/2 - (1/2:ℝ)^k/2 < 1/2 := sub_lt_self _ (by positivity)
  filter_upwards [ht.eventually (lt_mem_nhds hg), eventually_ge_atTop N,
    eventually_ge_atTop k] with n he hn hkn
  obtain ⟨A,hr,hs⟩ := rate hk₀ hkn
  refine (exponent_bound k (le_of_lt he) A hr hs).trans ?_
  have hlow : 4*(k:ℝ)/c ≤ √n := Real.le_sqrt_of_sq_le
    (hN.le.trans (Nat.cast_le.mpr hn))
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_div (by positivity), ← mul_div_assoc, mul_comm (16384:ℝ), mul_div_assoc]
  linarith only [(div_le_iff₀ hc).mp hlow,
    mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg n)]

/-- Exactly the sequences in the open error interval that approach one half
    have logarithmic ternary rank little-o of the square root of the dimension. -/
theorem walsh_near_half {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n ∧ ε n < 1/2) :
    ((fun n : ℕ => logb 2 (minRank n (ε n))) =o[atTop] (fun n : ℕ => √n)) ↔
      Tendsto ε atTop (𝓝 (1/2)) :=
  ⟨necessary hε, near_half_sufficient⟩

#print axioms near_half_sufficient
#print axioms walsh_near_half
end RectangleRigidity
