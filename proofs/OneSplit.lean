import Curve

/-!
Page 4 of the introduction, the short proof with one split.
Here n = t². This argument has its own sufficient cutoff t ≥ 91.
The main bound for n ≥ 100 is proved separately in Sharp.lean.
-/

namespace RigidityCurve
open Real

/-- Split off height 1/3 for the support estimate and use the full width
    for the rank estimate. The rectangle test subtracts n from each price. -/
theorem one_split_no_test {t : ℝ} (ht : 91 ≤ t) :
    ¬ RectangleTest (t^2) (1/t) (1 - 9/t^2) := by
  intro test
  have ht0 : 0 < t := by linarith
  let w := 11/(4*t)
  have hw0 : 0 < w := by unfold w; positivity
  have hw : t*w = 11/4 := by unfold w; field_simp
  have hw2 : t^2*w^2 = 121/16 := by rw [← mul_pow, hw]; norm_num
  have h := test 1 w 0 (2/3) (by norm_num) hw0 le_rfl hw0.le (by norm_num) (by norm_num)
  have hA : t^2 * (√(1^2 + 0^2) + (w-0)*(1/t)) = t^2 + 11/4 := by
    norm_num
    field_simp
    linarith only [hw]
  have hE : t^2 * (√(w^2 + (2/3)^2) + (1-2/3)*(1-9/t^2)) ≤ t^2 + 171/64 := by
    have hroot : √(w^2 + (2/3)^2) ≤ 2/3 + 3/4*w^2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      linarith only [sq_nonneg (w^2)]
    have hsplit : t^2 * ((1-2/3)*(1-9/t^2)) = t^2/3 - 3 := by field_simp; ring
    linarith only [hsplit, hw2, mul_le_mul_of_nonneg_left hroot (sq_nonneg t)]
  rw [hA, max_eq_left (by linarith only [hE] :
    t^2 * (√(w^2 + (2/3)^2) + (1-2/3)*(1-9/t^2)) ≤ t^2 + 11/4)] at h
  -- Squaring exposes the gap 2*(121/32 - 15/4) = 1/16.
  have hupper : t^2 * √(1^2 + w^2) ≤ t^2 + (15/4 + w) := by linarith only [h]
  have hexact : (t^2 * √(1^2 + w^2))^2 = t^4 + 121/16*t^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [congrArg (fun z : ℝ => t^2*z) hw2]
  have hsmall : w ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ ht0
    linarith only [hw, ht]
  have hcost : (15/4 + w)^2 ≤ 16 := by nlinarith only [hsmall, hw0]
  have hgap : 16 + 11/2*t < t^2/16 := by nlinarith only [ht]
  linarith only [pow_le_pow_left₀ (by positivity) hupper 2, hexact, hcost, hgap,
    congrArg (fun z : ℝ => t*z) hw]

#print axioms one_split_no_test
end RigidityCurve
