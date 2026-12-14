import Sharp

/-! The two parameter choices for the character-table bounds in Theorem 3.1. -/
namespace RigidityCurve

/-- At rank exponent a√m, an edit fraction of at most 2^(-9a²) fails the rectangle test. -/
theorem low_exclusion {m a : ℝ} (ha : 1 ≤ a) (ha' : 10*a ≤ Real.sqrt m) :
    ¬ RectangleTest m (a * Real.sqrt m / m) (1 - 9*a^2/m) := by
  have ha₀ : 0 < a := by linarith
  have hm : 0 < m := Real.sqrt_pos.mp (by linarith)
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  let x := a / Real.sqrt m
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1/10 := (div_le_iff₀ hs).mpr (by linarith)
  have hp : a * Real.sqrt m / m = x := by
    unfold x
    field_simp
    exact Real.sq_sqrt hm.le
  have hq : 9*a^2/m = 9*x^2 := by
    unfold x
    rw [div_pow, Real.sq_sqrt hm.le]
    ring
  have hscale : 1 ≤ m*x^2 := by
    have hid : m*x^2 = a^2 := by
      unfold x
      rw [div_pow, Real.sq_sqrt hm.le]
      field_simp
    rw [hid]
    nlinarith only [ha]
  rw [hp,hq]
  exact bisector_exclusion hm hx hx' hscale

/-- Reflect the rectangle across its diagonal to exchange the rank and support exponents. -/
theorem high_exclusion {m a : ℝ} (ha : 1 ≤ a) (ha' : 10*a ≤ Real.sqrt m) :
    ¬ RectangleTest m (1 - 9*a^2/m) (a * Real.sqrt m / m) := by
  intro test
  apply low_exclusion ha ha'
  intro L W u v hL hW hu hu' hv hv'
  rw [add_comm (L^2) (W^2), add_comm L W, max_comm]
  exact test W L v u hW hL hv hv' hu hu'

#print axioms low_exclusion
#print axioms high_exclusion

end RigidityCurve
