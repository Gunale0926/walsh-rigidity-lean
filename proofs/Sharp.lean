import Curve
import Mathlib.Analysis.Complex.Norm

/-! The bisector proof of Theorem 3.1. The coordinates of U and V are
    (a,x) and (q,b), respectively. We use the complex plane only to
    apply the reverse triangle inequality for Euclidean distances. -/
namespace RigidityCurve
open Real

private lemma chord_triangle (a b x q : ℝ) :
    √((q-1)^2 + b^2) ≤ √((a-q)^2+(b-x)^2) + √((a-1)^2+x^2) := by
  have h := dist_triangle (⟨q,b⟩ : ℂ) ⟨a,x⟩ 1
  rw [dist_comm (⟨q,b⟩ : ℂ) ⟨a,x⟩] at h
  simp only [dist_eq_norm_sub, Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h
  rw [show (x-b)^2 = (b-x)^2 by ring] at h
  exact h

/-- Compare the two sides of Lemma 3.2 when p=x, q=1−9x² and mx²≥1. -/
theorem bisector_exclusion {m x : ℝ} (hm : 0 < m) (hx : 0 < x)
    (hx' : x ≤ 1/10) (hscale : 1 ≤ m*x^2) :
    ¬ RectangleTest m x (1-9*x^2) := by
  intro test
  let q := 1-9*x^2
  let a := √(1-x^2)
  let b := √(1-q^2)
  have hx2 : x^2 ≤ 1/100 := by nlinarith only [hx,hx']
  have hq : 91/100 ≤ q := by unfold q; linarith only [hx2]
  have hq₀ : 0 < q := by linarith only [hq]
  have hc : x^2+q^2 < 1 := by
    unfold q
    nlinarith only [sq_pos_of_pos hx, mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)]
  have ha : 99/100 < a := Real.lt_sqrt_of_sq_lt (by linarith only [hx2])
  have ha₀ : 0 < a := by linarith only [ha]
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith only [hc, sq_nonneg x])
  have ha' : a^2 + x^2 = 1 := by
    unfold a; rw [Real.sq_sqrt (by linarith only [hx2])]; ring
  have hb' : b^2 + q^2 = 1 := by
    unfold b; rw [Real.sq_sqrt (by linarith only [hc, sq_nonneg x])]; ring
  have hprod : x*q ≤ a*b := by
    rw [mul_comm x]
    exact mul_le_mul (by nlinarith : q ≤ a) (by nlinarith : x ≤ b) hx.le ha₀.le
  have h := bisector_bound hm hx.le hq₀.le ha₀ hb ha' hb' hprod test
  -- Distances from e₁. For U we rationalize 2(1-a) = 2x²/(1+a).
  have hV : √((q-1)^2+b^2) = √18*x := by
    have hid : (q-1)^2 + b^2 = 18*x^2 := by
      linarith only [hb',show q=1-9*x^2 by rfl]
    rw [hid, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 18),Real.sqrt_sq hx.le]
  have hU : √((a-1)^2+x^2) ≤ 101/100*x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hid : ((a-1)^2+x^2)*(1+a) = 2*x^2 := by
      linarith only [ha', congrArg (fun z : ℝ => a*z) ha']
    apply le_of_mul_le_mul_right _ (show 0 < 1+a by positivity)
    linarith only [hid,mul_le_mul_of_nonneg_left ha.le (sq_nonneg x),sq_nonneg x]
  -- Reverse triangle inequality gives a squared distance larger than 10.4x².
  have hdist : 323/100*x ≤ √((a-q)^2+(b-x)^2) := by
    have h₁₈ : (106:ℝ)/25 ≤ √18 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [chord_triangle a b x q,hV,hU,mul_le_mul_of_nonneg_right h₁₈ hx.le]
  have hlo : 13/10 * (m*x^2) < m/8 * ((a-q)^2+(b-x)^2) := by
    have hs := pow_le_pow_left₀ (by positivity) hdist 2
    rw [Real.sq_sqrt (by positivity)] at hs
    linarith only [mul_le_mul_of_nonneg_left hs hm.le,hscale]
  -- The normalized bisector has coordinate sum at most 1 + (x+b)/(a+q).
  have hL : 19/10 < a+q := by linarith only [ha,hq]
  have hW : x+b ≤ (1+17/4)/10 := by
    have hbV : b ≤ √((q-1)^2+b^2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (q-1)])
    have h₁₈ : √18 ≤ (17:ℝ)/4 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith only [hbV,hV,mul_le_mul_of_nonneg_right h₁₈ hx.le,hx']
  have hD : a+q ≤ √((a+q)^2+(x+b)^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (x+b)])
  have hhi : (a+q + (x+b))/√((a+q)^2+(x+b)^2) < 128/100 := by
    rw [div_lt_iff₀ (by linarith only [hL,hD] : 0 < √((a+q)^2+(x+b)^2))]
    linarith only [hL,hW,hD]
  linarith only [hscale,hlo,h.1.trans h.2,hhi]

/-- The equivalent rescaling k=mx² and t=1/x. -/
theorem sharp_no_test {k t : ℝ} (hk : 1 ≤ k) (ht : 10 ≤ t) :
    ¬ RectangleTest (k*t^2) (1/t) (1 - 9/t^2) := by
  have ht₀ : 0 < t := by linarith
  have hk₀ : 0 < k := by linarith
  have he : k*t^2*(1/t)^2 = k := by field_simp
  rw [show 9/t^2 = 9*(1/t)^2 by ring]
  exact bisector_exclusion (by positivity) (by positivity)
    ((div_le_iff₀ ht₀).mpr (by linarith)) (by rwa [he])

#print axioms bisector_exclusion
#print axioms sharp_no_test
end RigidityCurve
