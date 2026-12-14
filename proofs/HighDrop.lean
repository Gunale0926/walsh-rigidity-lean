import BlockLower
import TensorBudget
import WalshAnyField

/-! Rank loss measured in bits. The explicit curve and its relative error
    bound need no large-dimension input beyond the Walsh curve theorem. -/
namespace RectangleRigidity
open Real
variable {n : ℕ} {d : ℝ} {K : Type} [Field K]

private theorem quarter_budget (hd : 2 ≤ d) (A : Matrix (Bits n) (Bits n) K)
    (hr : (A.rank : ℝ) ≤ (2 : ℝ)^((n : ℝ)-d)) :
    (A.rank : ℝ) ≤ (1/4 : ℝ)*(2 : ℝ)^n ∧ A.rank ≤ 2^n / 4 := by
  have h := hr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (sub_le_sub_left hd (n : ℝ)))
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast] at h
  norm_num at h
  refine ⟨by linarith, (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ?_⟩
  exact_mod_cast (show (A.rank:ℝ)*4 ≤ (2 : ℝ)^n by linarith)

private theorem quarter_edits (hK : ringChar K ≠ 2) (hn : 3 ≤ n) (hd : 2 ≤ d)
    (A : Matrix (Bits n) (Bits n) K) (hr : (A.rank : ℝ) ≤ (2 : ℝ)^((n : ℝ)-d)) :
    (9/8:ℝ) ≤ (edits (walsh n K) A : ℝ)/(2:ℝ)^n := by
  have h : 9*(2:ℝ)^n ≤ 8*(edits (walsh n K) A : ℝ) := by
    exact_mod_cast walsh_quarter_count hK hn A (quarter_budget hd A hr).2
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The finite curve term of Theorem 1.6. The quarter-rank count permits
    taking a genuine nonnegative logarithm of the edit ratio. -/
theorem walsh_drop_curve (hK : ringChar K ≠ 2) (hn : 3 ≤ n) (hd : 2 ≤ d)
    (hdn : d ≤ n) (A : Matrix (Bits n) (Bits n) K)
    (hr : (A.rank : ℝ) ≤ (2 : ℝ)^((n : ℝ)-d)) :
    √(d*(2*n-d)) - √(8*√2*n) ≤ logb 2 ((edits (walsh n K) A : ℝ)/(2:ℝ)^n) := by
  let x := logb 2 ((edits (walsh n K) A : ℝ)/(2:ℝ)^n)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hratio := quarter_edits hK hn hd A hr
  have hs : 0 < (edits (walsh n K) A : ℝ)/(2:ℝ)^n := by linarith
  have hx : 0 ≤ x := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hs).mpr
    (by rw [Real.rpow_zero]; linarith)
  have he : (edits (walsh n K) A : ℝ) ≤ (2:ℝ)^((n:ℝ)*(1+x/n)) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hn₀.ne', Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hs]
    exact le_of_eq (mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)).symm
  have hp : 0 ≤ 1 - d/n := sub_nonneg.mpr ((div_le_one hn₀).mpr hdn)
  have hr' : (A.rank : ℝ) ≤ (2 : ℝ)^((n:ℝ)*(1-d/n)) := by
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hn₀.ne']
  have h := (WalshAnyField.walsh_curve hK (by omega) hp (div_nonneg hx hn₀.le) A hr' he).1
  have scaled := (le_div_iff₀ hn₀).mp h
  have scale (z : ℝ) : √z * n = √((n:ℝ)^2*z) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn₀.le, mul_comm]
  rw [sub_mul, scale, scale,
    show (n:ℝ)^2 * (1 - (1-d/n)^2) = d*(2*n-d) by field_simp; ring,
    show (n:ℝ)^2 * (8*√2/n) = 8*√2*n by field_simp] at scaled
  exact scaled

/-- Explicit relative error, tending to zero as d tends to infinity,
    uniformly for d ≤ n. -/
theorem walsh_drop_relative (hK : ringChar K ≠ 2) (hn : 3 ≤ n) (hd : 2 ≤ d)
    (hdn : d ≤ n) (A : Matrix (Bits n) (Bits n) K)
    (hr : (A.rank : ℝ) ≤ (2 : ℝ)^((n : ℝ)-d)) :
    (1 - √(8*√2/d)) * √(d*(2*n-d)) ≤ logb 2 ((edits (walsh n K) A : ℝ)/(2:ℝ)^n) := by
  refine le_trans ?_ (walsh_drop_curve hK hn hd hdn A hr)
  rw [sub_mul, one_mul]
  apply sub_le_sub_left
  have hd₀ : 0 < d := by linarith
  rw [← Real.sqrt_mul (by positivity), ← mul_assoc, div_mul_cancel₀ _ hd₀.ne']
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem zero_rank_edits (A : Matrix (Bits n) (Bits n) K) (hz : A.rank = 0) :
    edits (walsh n K) A = 2^n * 2^n := by
  have hker : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hz
  have hA : A = 0 := by
    ext i j
    have hcol : A.col j ∈ LinearMap.range A.mulVecLin :=
      ⟨Pi.single j 1, A.mulVec_single_one j⟩
    rw [hker, Submodule.mem_bot] at hcol
    exact congrFun hcol i
  have nz (i j : Bits n) : walsh n K i j ≠ 0 := by
    simp only [walsh, Matrix.of_apply]
    split <;> simp
  rw [hA]
  simp [edits, nz, Bits, ZMod.card]

/-- Proposition 6.2, first inequality. Split at √n = 36, treating n = 1,2,3 separately. -/
theorem walsh_eighth_of_budget (hK : ringChar K ≠ 2) (budget : TensorBudget K)
    (hn : 1 ≤ n) (A : Matrix (Bits n) (Bits n) K)
    (hr : (A.rank:ℝ) ≤ (1/8:ℝ)*(2:ℝ)^n) :
    (2:ℝ)^n * (2:ℝ)^(√n/32) < (edits (walsh n K) A : ℝ) := by
  by_cases ht : 36 ≤ √n
  · rw [show √n/32 = 1/32 * √n by ring]
    exact budget (by omega) (by norm_num) (by norm_num) (by norm_num) (eighth_numbers ht) A hr
  have hr' : A.rank ≤ 2^n / 8 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    exact_mod_cast (show (A.rank:ℝ)*8 ≤ (2 : ℝ)^n by linarith)
  by_cases h₄ : 4 ≤ n
  · have hh : 9*(2:ℝ)^n ≤ 4*(edits (walsh n K) A : ℝ) := by
      exact_mod_cast walsh_eighth_count_strong hK h₄ A hr'
    have hpow := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : √n/32 ≤ 36/32)).trans_lt eighth_small
    linarith only [hh, mul_lt_mul_of_pos_left hpow (by positivity : 0 < (2:ℝ)^n)]
  have hs : 2*(2:ℝ)^n ≤ (edits (walsh n K) A : ℝ) := by
    by_cases h₃ : 3 ≤ n
    · exact_mod_cast walsh_eighth_count hK h₃ A hr'
    have h : n = 1 ∨ n = 2 := by omega
    have hz : A.rank = 0 := by
      have hb : 2^n / 8 = 0 := by rcases h with rfl | rfl <;> norm_num
      omega
    rw [zero_rank_edits A hz]
    rcases h with rfl | rfl <;> norm_num
  have hroot : √n ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast
    (show n ≤ 2^2 by omega)⟩
  have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    (by linarith : √n/32 < 1)
  rw [Real.rpow_one] at hpow
  rw [mul_comm] at hs
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hpow (by positivity)) hs

/-- Proposition 6.2, second inequality. Split at √n = 170. -/
theorem walsh_quarter_of_budget (hK : ringChar K ≠ 2) (budget : TensorBudget K)
    (hn : 3 ≤ n) (A : Matrix (Bits n) (Bits n) K)
    (hr : (A.rank:ℝ) ≤ (1/4:ℝ)*(2:ℝ)^n) :
    (2:ℝ)^n * (2:ℝ)^(√n/1024) < (edits (walsh n K) A : ℝ) := by
  by_cases ht : 170 ≤ √n
  · rw [show √n/1024 = 1/1024 * √n by ring]
    exact budget (by omega) (by norm_num) (by norm_num) (by norm_num) (quarter_numbers ht) A hr
  have hr' : A.rank ≤ 2^n / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    exact_mod_cast (show (A.rank:ℝ)*4 ≤ (2 : ℝ)^n by linarith)
  have hh : 9*(2:ℝ)^n ≤ 8*(edits (walsh n K) A : ℝ) := by
    exact_mod_cast walsh_quarter_count hK hn A hr'
  have hpow := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith : √n/1024 ≤ 170/1024)).trans_lt quarter_small
  linarith only [hh, mul_lt_mul_of_pos_left hpow (by positivity : 0 < (2:ℝ)^n)]

/-- Theorem 1.6. Use the curve for d ≥ 16, the eighth-rank estimate for
    3 ≤ d < 16, and the quarter-rank estimate for 2 ≤ d < 3. -/
theorem walsh_high_drop (hK : ringChar K ≠ 2) (budget : TensorBudget K)
    (hn : 3 ≤ n) (hd : 2 ≤ d) (hdn : d ≤ n) (A : Matrix (Bits n) (Bits n) K)
    (hr : (A.rank : ℝ) ≤ (2 : ℝ)^((n : ℝ)-d)) :
    max (√(n*d)/2048) (√(d*(2*n-d)) - √(8*√2*n)) ≤
      logb 2 ((edits (walsh n K) A : ℝ)/(2:ℝ)^n) := by
  refine max_le ?_ (walsh_drop_curve hK hn hd hdn A hr)
  have hd₀ : 0 < d := by linarith
  by_cases h₁₆ : 16 ≤ d
  · have hc : √(8*√2/d) ≤ 9/10 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hd₀).mpr ?_⟩
      have h₂ : √2 ≤ (3:ℝ)/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    have hw : √(n*d) ≤ √(d*(2*n-d)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    refine le_trans ?_ (walsh_drop_relative hK hn hd hdn A hr)
    nlinarith only [hw, Real.sqrt_nonneg (n*d),
      mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (d*(2*n-d)))]
  have hq := quarter_edits hK hn hd A hr
  have hfour : √d ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by linarith),
      Real.sqrt_mul (Nat.cast_nonneg n)]
  by_cases h₃ : 3 ≤ d
  · have h := hr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (sub_le_sub_left h₃ (n : ℝ)))
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_natCast] at h
    norm_num at h
    have hh := walsh_eighth_of_budget hK budget (by omega) A (by linarith)
    refine le_trans (b := (2:ℝ)^(√n/32)) ?_ ?_
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left hfour (Real.sqrt_nonneg n), Real.sqrt_nonneg n]
    · rw [le_div_iff₀ (by positivity), mul_comm]
      exact hh.le
  · have hh := walsh_quarter_of_budget hK budget hn A (quarter_budget hd A hr).1
    refine le_trans (b := (2:ℝ)^(√n/1024)) ?_ ?_
    · have htwo : √d ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left htwo (Real.sqrt_nonneg n)]
    · rw [le_div_iff₀ (by positivity), mul_comm]
      exact hh.le

#print axioms walsh_drop_curve
#print axioms walsh_drop_relative
#print axioms walsh_eighth_of_budget
#print axioms walsh_quarter_of_budget
#print axioms walsh_high_drop
end RectangleRigidity
