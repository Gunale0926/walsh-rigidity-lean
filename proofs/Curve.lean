import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Scalar deductions for Theorems 1.2 and 1.6. PriceBounds records the
exponential sum and the two price estimates on a common rectangle.
RectangleTest is their centered consequence. The matrix inputs, in particular
the spectral theorem and the two finite small-drop estimates, are external
hypotheses. All quantities in this file are real.
-/
namespace RigidityCurve

open Real

def RectangleTest (m p q : ℝ) : Prop :=
  ∀ L W u v : ℝ, 0 < L → 0 < W → 0 ≤ u → u ≤ W → 0 ≤ v → v ≤ L →
    m * √(L^2 + W^2) ≤
      max (m * (√(L^2 + u^2) + (W-u)*p))
          (m * (√(W^2 + v^2) + (L-v)*q)) + (L+W)

private lemma tangent {L W p a : ℝ} (hL : 0 < L) (hp : 0 ≤ p) (ha : 0 < a)
    (hu : a^2 + p^2 = 1) (h : L*p ≤ W*a) :
    ∃ u, 0 ≤ u ∧ u ≤ W ∧ √(L^2 + u^2) + (W-u)*p = L*a + W*p := by
  refine ⟨L*p/a, by positivity, (div_le_iff₀ ha).2 h, ?_⟩
  have hsq : L^2 + (L*p/a)^2 = (L/a)^2 := by
    field_simp
    exact hu
  rw [hsq, Real.sqrt_sq (by positivity : 0 ≤ L/a)]
  field_simp
  nlinarith only [congrArg (fun x : ℝ => L * x) hu]

/-- Lemma 3.2. We use the unnormalized bisector (L,W) = U+V and
    divide through by its length D, retaining the exact additive cost. -/
theorem bisector_bound {m p q a b : ℝ}
    (hm : 0 < m) (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (ha' : a^2 + p^2 = 1) (hb' : b^2 + q^2 = 1)
    (hprod : p*q ≤ a*b) (test : RectangleTest m p q) :
    let L := a+q
    let W := p+b
    let D := √(L^2+W^2)
    m/8 * ((a-q)^2 + (b-p)^2) ≤ m*(1-D/2) ∧ m*(1-D/2) ≤ (L+W)/D := by
  intro L W D
  have hL : 0 < L := by unfold L; positivity
  have hW : 0 < W := by unfold W; positivity
  have hD : 0 < D := by unfold D; positivity
  have hD2 : D^2 = L^2+W^2 := Real.sq_sqrt (by positivity)
  obtain ⟨u,hu,hu',hU⟩ := tangent hL hp ha ha' (show L*p ≤ W*a by
    unfold L W; nlinarith only [hprod])
  obtain ⟨v,hv,hv',hV⟩ := tangent hW hq hb hb' (show W*q ≤ L*b by
    unfold L W; nlinarith only [hprod])
  have h := test L W u v hL hW hu hu' hv hv'
  have h1 : L*a + W*p = D^2/2 := by
    rw [hD2]; unfold L W; nlinarith only [ha',hb']
  have h2 : W*b + L*q = D^2/2 := by
    rw [hD2]; unfold L W; nlinarith only [ha',hb']
  rw [hU,hV,h1,h2,max_self] at h
  have hchord : (a-q)^2 + (b-p)^2 ≤ 8*(1-D/2) := by
    have he : (a-q)^2 + (b-p)^2 + D^2 = 4 := by
      rw [hD2]; unfold L W; nlinarith only [ha',hb']
    nlinarith only [he, sq_nonneg (2-D)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hchord hm.le]
  · apply (le_div_iff₀ hD).mpr
    change m * D ≤ _ at h
    linarith only [h]

private lemma chord {m p q a b : ℝ}
    (hm : 0 < m) (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (ha' : a^2 + p^2 = 1) (hb' : b^2 + q^2 = 1)
    (hprod : p*q ≤ a*b) (test : RectangleTest m p q) :
    m * ((a-q)^2 + (b-p)^2) ≤ 8 * √2 := by
  have hbnd := bisector_bound hm hp hq ha hb ha' hb' hprod test
  let L := a+q
  let W := p+b
  let D := √(L^2+W^2)
  have hD : 0 < D := by unfold D L W; positivity
  have hD2 : D^2 = L^2+W^2 := Real.sq_sqrt (by positivity)
  have hsum : L+W ≤ √2 * D := by
    have hs : (√2 * D)^2 = 2 * (L^2+W^2) := by
      rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),hD2]
    nlinarith [sq_nonneg (L-W),show 0 ≤ √2 * D by positivity]
  have hc := (hbnd.1.trans hbnd.2).trans ((div_le_iff₀ hD).mpr hsum)
  linarith only [hc]

theorem finite_curve {m p q : ℝ} (hm : 0 < m) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (test : p^2 + q^2 < 1 → RectangleTest m p q) :
    √(1-p^2) - √(8*√2/m) ≤ q ∧ √(1-q^2) - √(8*√2/m) ≤ p := by
  by_cases hd : p^2+q^2 < 1
  · let a := √(1-p^2)
    let b := √(1-q^2)
    have ha : 0 < a := Real.sqrt_pos.2 (by nlinarith [sq_nonneg q])
    have hb : 0 < b := Real.sqrt_pos.2 (by nlinarith [sq_nonneg p])
    have ha' : a^2 + p^2 = 1 := by
      unfold a; rw [Real.sq_sqrt (by nlinarith [sq_nonneg q])]; ring
    have hb' : b^2 + q^2 = 1 := by
      unfold b; rw [Real.sq_sqrt (by nlinarith [sq_nonneg p])]; ring
    have hprod : p*q ≤ a*b := by
      rw [mul_comm p]
      exact mul_le_mul (by nlinarith : q ≤ a) (by nlinarith : p ≤ b) hp ha.le
    have hc := chord hm hp hq ha hb ha' hb' hprod (test hd)
    have hc' : (a-q)^2+(b-p)^2 ≤ 8*√2/m := by
      rw [le_div_iff₀ hm, mul_comm]; exact hc
    constructor
    · have h : a-q ≤ √(8*√2/m) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (b-p)])
      change a - _ ≤ q
      linarith
    · have h : b-p ≤ √(8*√2/m) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (a-q)])
      change b - _ ≤ p
      linarith
  · have hz := Real.sqrt_nonneg (8*√2/m)
    constructor
    · linarith [Real.sqrt_le_iff.2 (And.intro hq (show 1-p^2 ≤ q^2 by linarith))]
    · linarith [Real.sqrt_le_iff.2 (And.intro hp (show 1-q^2 ≤ p^2 by linarith))]


/-- For the application, x is log₂(max{N,s}/N). Only the substitution is proved here. -/
theorem rank_drop {m d x : ℝ} (hm : 0 < m) (hd : d ≤ m) (hx : 0 ≤ x)
    (test : (1-d/m)^2+(x/m)^2 < 1 → RectangleTest m (1-d/m) (x/m)) :
    √(d*(2*m-d)) - √(8*√2*m) ≤ x := by
  have hp : 0 ≤ 1-d/m := sub_nonneg.mpr ((div_le_one hm).mpr hd)
  have hc := (finite_curve hm hp (div_nonneg hx hm.le) test).1
  have scale (z : ℝ) : √z * m = √(m^2*z) := by
    rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le, mul_comm]
  have h := (le_div_iff₀ hm).mp hc
  rw [sub_mul, scale, scale] at h
  rw [show m^2 * (1-(1-d/m)^2) = d*(2*m-d) by field_simp; ring,
      show m^2 * (8*√2/m) = 8*√2*m by field_simp] at h
  exact h

/-- A numerical input with the precise exponential sum and both uncentered
    price bounds for positive rectangle dimensions. -/
def PriceBounds (m p q : ℝ) : Prop :=
  ∀ L W : ℝ, 0 < L → 0 < W → ∃ A E : ℝ,
    (2:ℝ)^((m*(L+√(L^2+W^2)))/(L+W)) ≤ (2:ℝ)^(A/(L+W)) + (2:ℝ)^(E/(L+W)) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ W → A ≤ m*(L + √(L^2+u^2)) + (W-u)*(m*p)) ∧
    (∀ v : ℝ, 0 ≤ v → v ≤ L → E ≤ m*(L + √(v^2+W^2)) + (L-v)*(m*q))

private theorem sum_cost {T A E k : ℝ} (hk : 0 < k)
    (h : (2:ℝ)^(T/k) ≤ (2:ℝ)^(A/k) + (2:ℝ)^(E/k)) :
    T ≤ max A E + k := by
  by_contra! ht
  have aux : ∀ z : ℝ, z + k < T → (2:ℝ)^(z/k) * 2 < (2:ℝ)^(T/k) := by
    intro z hz
    have ha := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      (div_lt_div_of_pos_right hz hk)
    rw [add_div,div_self hk.ne',Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one] at ha
    exact ha
  linarith only [h, aux A (by linarith [le_max_left A E]), aux E (by linarith [le_max_right A E])]

theorem price_to_test {m p q : ℝ} (prices : PriceBounds m p q) :
    RectangleTest m p q := by
  intro L W u v hL hW hu hu' hv hv'
  obtain ⟨A,E,hs,hA,hE⟩ := prices L W hL hW
  have h := sum_cost (add_pos hL hW) hs
  have ha := hA u hu hu'
  have he := hE v hv hv'
  rw [add_comm (v^2) (W^2)] at he
  rcases le_total A E with hAE|hEA
  · rw [max_eq_right hAE] at h
    refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
    linarith only [he,h]
  · rw [max_eq_left hEA] at h
    refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    linarith only [ha,h]

/-- The scalar combination in Theorem 1.6. The four-block argument gives
    x = log₂(s/N) ≥ 0. The two small-d inputs follow from Proposition 6.2. -/
theorem combined_lower {n d x : ℝ} (hn : 0 < n) (hd : d ≤ n) (hd' : 2 ≤ d)
    (hx : 0 ≤ x) (quarter : √n/1024 ≤ x) (eighth : 3 ≤ d → √n/32 ≤ x)
    (prices : (1-d/n)^2+(x/n)^2 < 1 → PriceBounds n (1-d/n) (x/n)) :
    max (√(n*d)/2048) (√(d*(2*n-d)) - √(8*√2*n)) ≤ x := by
  have hc := rank_drop hn hd hx (fun h => price_to_test (prices h))
  refine max_le ?_ hc
  have hd0 : 0 < d := by linarith
  by_cases hl : 16 ≤ d
  · have hD : √(n*d) ≤ √(d*(2*n-d)) := Real.sqrt_le_sqrt (by
      nlinarith only [mul_le_mul_of_nonneg_left hd hd0.le])
    have he : √(8*√2*n) ≤ 9/10*√(n*d) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ n*d)]
      have hr : √2 ≤ (3:ℝ)/2 := Real.sqrt_le_iff.2 (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hr hn.le, mul_le_mul_of_nonneg_left hl hn.le,hn]
    linarith only [he,hD,hc,Real.sqrt_nonneg (n*d)]
  · rw [Real.sqrt_mul hn.le]
    by_cases h3 : 3 ≤ d
    · have hs : √d ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num,by linarith⟩
      linarith only [eighth h3, Real.sqrt_nonneg n, mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg n)]
    · have hs : √d ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num,by linarith⟩
      linarith only [quarter, mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg n)]

#print axioms price_to_test
#print axioms bisector_bound
#print axioms finite_curve
#print axioms rank_drop
#print axioms combined_lower
end RigidityCurve
