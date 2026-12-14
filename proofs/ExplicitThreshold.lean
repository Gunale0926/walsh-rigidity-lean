import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Explicit parameters in the character-table estimate below half rank. -/
namespace RectangleRigidity
open Real

private theorem log_two_upper : Real.log 2 ≤ 4/5 := by
  have h : √(√2) ≤ (6:ℝ)/5 := by
    rw [Real.sqrt_le_iff, Real.sqrt_le_iff]
    norm_num
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < √(√2))
  rw [Real.log_sqrt (by positivity), Real.log_sqrt (by norm_num)] at he
  linarith

private theorem quarter_power {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) :
    (2:ℝ)^a ≤ 1+a := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by norm_num)]
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
  have h : (1+a)⁻¹ ≤ 1 - a*(4/5) := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  linarith only [h, mul_le_mul_of_nonneg_left log_two_upper ha.le]

/-- Round the number of translates up strictly. The logarithmic slack
    more than pays for the extra translate at the stated size cutoff. -/
private theorem threshold_rounds {m ε : ℝ} (hm : 32 ≤ m) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ l : ℕ, 0 < l ∧ (l:ℝ) ≤ 2*m/ε ∧ (2:ℝ)^m * (1-ε/2)^l < 1 := by
  let a := 2*m*Real.log 2/ε
  have hm₀ : 0 < m := by linarith
  have ha : 0 ≤ a := by
    unfold a
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let l := ⌊a⌋₊ + 1
  have hl : a < (l:ℝ) := by simpa only [l, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one a
  refine ⟨l, Nat.succ_pos _, ?_, ?_⟩
  · have h : (l:ℝ) ≤ a+1 := by
      unfold l
      push_cast
      exact add_le_add_left (Nat.floor_le ha) _
    apply h.trans
    unfold a
    rw [div_add_one hε.ne', div_le_div_iff_of_pos_right hε]
    linarith only [mul_le_mul_of_nonneg_left log_two_upper hm₀.le, hm, hε']
  · have hr : 0 < 1-ε/2 := by linarith
    apply (Real.log_lt_log_iff (by positivity) (by norm_num)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_pow, Real.log_one]
    have h := (div_lt_iff₀ hε).mp hl
    linarith only [h, mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr)
      (Nat.cast_nonneg l)]

private theorem threshold_prices {m ε x w B e : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hx : 2 ≤ x) (hm : 0 < m) (hw : 0 < w) (hw' : w ≤ 1/2) (hw₂ : m*w^2 = 4*x)
    (hb : 2*w*B ≤ ε/4) (he : w*e ≤ ε/8) (hp : (2:ℝ)^(-x) = ε/4) :
    let Q := w+√(1+w^2)
    (1-ε/2)*(2:ℝ)^(2*w*B/Q) + (2:ℝ)^((w*e - m*(√(1+w^2)-1))/Q) < 1 := by
  let R := √(1+w^2)
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (by nlinarith)
  have hR' : R ≤ 9/8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hQ : 0 < w+R := by linarith
  have hA : 2*w*B/(w+R) ≤ ε/4 := by
    rw [div_le_iff₀ hQ]
    exact hb.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hz : 9/5*x ≤ m*(R-1) := by
    have hid : m*(R-1)*(R+1) = 4*x := by
      have hs : R^2 = 1+w^2 := Real.sq_sqrt (by positivity)
      rw [show m*(R-1)*(R+1) = m*(R^2-1) by ring, hs, add_sub_cancel_left, hw₂]
    linarith only [hid, hx, mul_le_mul_of_nonneg_left hR'
      (mul_nonneg hm.le (sub_nonneg.mpr hR))]
  have hE : (w*e - m*(R-1))/(w+R) ≤ -x := by
    rw [div_le_iff₀ hQ]
    linarith only [hz, hx, he, hε', mul_le_mul_of_nonneg_left
      (show w+R ≤ 13/8 by linarith) (show 0 ≤ x by linarith)]
  have hA' := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hA).trans
      (quarter_power (by positivity) (by linarith))) (show 0 ≤ 1-ε/2 by linarith)
  have hE' := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hE).trans hp.le
  change (1-ε/2)*(2:ℝ)^(2*w*B/(w+R)) + (2:ℝ)^((w*e - m*(R-1))/(w+R)) < 1
  linarith only [hA',hE',sq_pos_of_pos hε]

/-- With m = log₂ N and x = log₂ (4/ε), use width 2√(x/m) and
    floor(2 ln N / ε) + 1 translates. The size parameter m may be real. -/
theorem explicit_threshold {m ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hm : 16*Real.logb 2 (4/ε) ≤ m) :
    let N := (2:ℝ)^m
    let x := Real.logb 2 (4/ε)
    let s := ε^2 * N/(32*m) * (2:ℝ)^((ε/16)*Real.sqrt (m/x))
    let α := (1-ε)/2
    ∃ D : ℝ, 0 < D ∧ ∃ l : ℕ, 0 < l ∧ ∃ w : ℝ, 0 < w ∧
      let r := 2*(α+2*s/(N*D))
      let Q := w+Real.sqrt (1+w^2)
      r*(2:ℝ)^(2*w*Real.logb 2 (2*(l:ℝ)*D)/Q) +
        (2:ℝ)^((w*Real.logb 2 (s/N) - m*(Real.sqrt (1+w^2)-1))/Q) < 1 ∧ N*r^l < 1 := by
  intro N x s α
  change 16*x ≤ m at hm
  have hx : 2 ≤ x := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2)
      (by positivity : 0 < 4/ε)).mpr
    rw [le_div_iff₀ hε]
    norm_num
    linarith
  have hx₀ : 0 < x := by linarith
  have hm₀ : 0 < m := by linarith
  have hN : 0 < N := by unfold N; positivity
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨l,hl,hl',hcover⟩ := threshold_rounds (by linarith : 32 ≤ m) hε hε'
  let D := 8*s/(N*ε)
  let w := 2*√(x/m)
  let a := ε/16*√(m/x)
  have hD : 0 < D := by unfold D; positivity
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 1/2 := by
    have h : √(x/m) ≤ 1/4 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ hm₀]
      linarith
    unfold w
    linarith
  have hw₂ : m*w^2 = 4*x := by
    unfold w
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hwa : w*a = ε/8 := by
    have hid : √(x/m)*√(m/x) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show x/m*(m/x) = 1 by field_simp, Real.sqrt_one]
    unfold w a
    linarith only [congrArg (fun z : ℝ => ε*z) hid]
  have hB : 2*w*logb 2 (2*(l:ℝ)*D) ≤ ε/4 := by
    have he : 2*(2*m/ε)*D = (2:ℝ)^a := by
      unfold D s a
      field_simp
      ring
    have hb : logb 2 (2*(l:ℝ)*D) ≤ a := by
      rw [Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity), ← he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl' (by norm_num)) hD.le
    linarith only [mul_le_mul_of_nonneg_left hb hw.le,hwa]
  have he : w*logb 2 (s/N) ≤ ε/8 := by
    have hb : logb 2 (s/N) ≤ a := by
      rw [Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)]
      have hid : s/N = ε^2/(32*m) * (2:ℝ)^a := by unfold s a; field_simp
      rw [hid]
      apply mul_le_of_le_one_left (by positivity)
      rw [div_le_one (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hb hw.le).trans hwa.le
  have hp : (2:ℝ)^(-x) = ε/4 := by
    unfold x
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), inv_div]
  have hr : 2*(α+2*s/(N*D)) = 1-ε/2 := by
    have hr₀ : 2*s/(N*D) = ε/4 := by unfold D; field_simp; norm_num
    rw [hr₀]
    unfold α
    ring
  refine ⟨D,hD,l,hl,w,hw,?_⟩
  dsimp only
  rw [hr]
  exact ⟨threshold_prices hε hε' hx hm₀ hw hw' hw₂ hB he hp, hcover⟩

#print axioms explicit_threshold
end RectangleRigidity
