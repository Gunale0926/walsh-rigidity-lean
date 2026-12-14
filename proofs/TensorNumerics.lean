import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The two parameter rows of Proposition 6.2. -/
namespace RectangleRigidity
open Real

def TensorNumbers (n : ℕ) (α c b L : ℝ) : Prop :=
  let t := Real.sqrt n
  let w := L/t
  let Q := w+Real.sqrt (1+w^2)
  let ρ := α + 2/(2:ℝ)^b
  (2*ρ/(1-ρ))*(2:ℝ)^(2*w*(1+b+c*t)/Q) +
    (2:ℝ)^((w*(c*t) - n*(Real.sqrt (1+w^2)-1))/Q) < 1

/-- The two crossover estimates at the end of the proof. -/
theorem eighth_small : (2:ℝ)^((36:ℝ)/32) < 9/4 := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem quarter_small : (2:ℝ)^((170:ℝ)/1024) < 9/8 := by
  refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (170:ℝ)/1024 ≤ 172/1024)) ?_
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (256:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem eighth_u : (2:ℝ)^((51:ℝ)/50) < 203/100 := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (50:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem eighth_v : (2:ℝ)^(-(9:ℝ)/5) < 29/100 := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (5:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem quarter_u : (2:ℝ)^((3:ℝ)/10) < 124/100 := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (10:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- The elementary bounds on the two normalized price exponents. -/
private theorem tensor_exponents {t z L b c u v : ℝ}
    (hz : 0 < z) (ht : z ≤ t) (hL : 0 < L) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 2 * L * (c + (b+1)/z) ≤ u)
    (hv' : v*(1+L/z+L^2/(2*z^2)) + L*c ≤ L^2/2 - L^4/(8*z^2)) :
    let w := L/t
    let Q := w + √(1+w^2)
    2*w*(1+b+c*t)/Q ≤ u ∧ (w*(c*t) - t^2*(√(1+w^2)-1))/Q ≤ -v := by
  intro w Q
  let R := √(1+w^2)
  have ht₀ := hz.trans_le ht
  have hw : 0 < w := div_pos hL ht₀
  have hw' : w ≤ L/z := div_le_div_of_nonneg_left hL.le hz ht
  have hwt : w*t = L := div_mul_cancel₀ _ ht₀.ne'
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (by nlinarith)
  have hR₂ : R^2 = 1+w^2 := Real.sq_sqrt (by positivity)
  have hR' : R ≤ 1+w^2/2 := by nlinarith [sq_nonneg (R-1)]
  have hQ : 1 ≤ Q := by change 1 ≤ w+R; linarith
  have hQ₀ : 0 < Q := by linarith
  constructor
  · rw [div_le_iff₀ hQ₀]
    calc
      _ = 2*w*(1+b) + 2*c*(w*t) := by ring
      _ ≤ 2*(L/z)*(1+b) + 2*c*L := by rw [hwt]; gcongr
      _ = 2*L*(c+(b+1)/z) := by ring
      _ ≤ u := hu'
      _ ≤ u*Q := le_mul_of_one_le_right hu hQ
  have hw₂ := pow_le_pow_left₀ hw.le hw' 2
  have hQ' : Q ≤ 1+L/z+L^2/(2*z^2) := by
    change w+R ≤ _
    rw [show (L/z)^2 = L^2/z^2 by ring] at hw₂
    rw [show L^2/(2*z^2) = L^2/z^2/2 by ring]
    linarith only [hw', hR', hw₂]
  have hlo : w^2/2 - w^4/8 ≤ R-1 := by
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hR) (show R-1 ≤ w^2/2 by linarith) 2
    nlinarith only [hR₂, hsq]
  have hZ : L^2/2 - L^4/(8*z^2) ≤ t^2*(R-1) := by
    calc
      _ = L^2/2 - L^2/8 * (L/z)^2 := by ring
      _ ≤ L^2/2 - L^2/8 * w^2 := by gcongr
      _ = t^2*(w^2/2 - w^4/8) := by rw [← hwt]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
  rw [div_le_iff₀ hQ₀, show w*(c*t) = L*c by rw [←hwt]; ring]
  change L*c - t^2*(R-1) ≤ -v*Q
  linarith only [hv', hZ, mul_le_mul_of_nonneg_left hQ' hv]

private theorem tensor_numbers_of {n : ℕ} {α c b L z u v : ℝ}
    (hz : 0 < z) (ht : z ≤ Real.sqrt n) (hL : 0 < L) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 2 * L * (c + (b+1)/z) ≤ u)
    (hv' : v*(1+L/z+L^2/(2*z^2)) + L*c ≤ L^2/2 - L^4/(8*z^2))
    (hnum : let ρ := α + 2/(2:ℝ)^b
            let r := 2*ρ/(1-ρ)
            0 ≤ r ∧ r*(2:ℝ)^u + (2:ℝ)^(-v) < 1) :
    TensorNumbers n α c b L := by
  obtain ⟨h₁,h₂⟩ := tensor_exponents hz ht hL hb hu hv hu' hv'
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at h₂
  have e {a b : ℝ} (h : a ≤ b) := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (e h₁) hnum.1) (e h₂)) hnum.2

/-- First row, with λ₀ = 18/55, u = 51/50 and v = 9/5. -/
theorem eighth_numbers {n : ℕ} (ht : 36 ≤ Real.sqrt n) :
    TensorNumbers n (1/8) (1/32) 7 2 := by
  refine tensor_numbers_of (u:=51/50) (v:=9/5) (by norm_num) ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hv := eighth_v
  rw [neg_div] at hv
  norm_num
  linarith only [eighth_u, hv]

/-- Second row, with λ₀ = 130/191, u = 3/10 and v = 3. -/
theorem quarter_numbers {n : ℕ} (ht : 170 ≤ Real.sqrt n) :
    TensorNumbers n (1/4) (1/1024) 9 (5/2) := by
  refine tensor_numbers_of (u:=3/10) (v:=3) (by norm_num) ht
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num
  linarith only [quarter_u]

#print axioms eighth_small
#print axioms quarter_small
#print axioms eighth_numbers
#print axioms quarter_numbers

end RectangleRigidity
