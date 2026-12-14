import ParityBlocks
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Concentration under division by three and parity-preserving rounding. -/
namespace RectangleRigidity.Parity
open Real Finset ProbabilityTheory MeasureTheory
variable {Ω : Type} [Fintype Ω] {P : Law Ω} {σ τ d : ℝ}

/-- Hoeffding's lemma for a finite real-valued random variable. -/
private theorem bounded_mgf {a b : ℝ} (hab : a ≤ b) (X : Ω → ℝ)
    (h : ∀ z, X z ∈ Set.Icc a b) : SubG P X ((b-a)/2) := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let p := PMF.ofFintype (fun z => ENNReal.ofReal (P.mass z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => P.nonneg z),P.total,ENNReal.ofReal_one])
  have avg (Y : Ω → ℝ) : (∫ z, Y z ∂p.toMeasure) = P.mean Y := by
    rw [PMF.integral_eq_sum]
    refine sum_congr rfl fun z _ => ?_
    simp [p,PMF.ofFintype_apply,ENNReal.toReal_ofReal (P.nonneg _)]
  intro t
  have hm := hasSubgaussianMGF_of_mem_Icc (μ:=p.toMeasure)
    (measurable_of_finite X).aemeasurable (Filter.Eventually.of_forall h)
  have ht := hm.mgf_le t
  rw [mgf,avg,avg] at ht
  have hx : (↑((‖b-a‖₊ / 2)^2 : NNReal) : ℝ) * t^2 / 2 = (t*((b-a)/2))^2/2 := by
    simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,coe_nnnorm,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)]
    ring
  rw [hx] at ht
  exact ht

theorem subG_bit {A : Ω → ℕ} (h : ∀ x, A x ≤ 1) :
    SubG P (fun z => (A z : ℝ)) (1/2) := by
  simpa only [sub_zero] using bounded_mgf (P:=P) (by norm_num : (0:ℝ) ≤ 1)
    (fun z => (A z:ℝ)) (fun z => ⟨Nat.cast_nonneg _,by exact_mod_cast h z⟩)

/-- The convex combination form of the exponential moment argument
    for dependent sums. The two parameters add without independence. -/
private theorem SubG.add {X Y : Ω → ℝ} (h : SubG P X σ) (g : SubG P Y τ)
    (hs : 0 < σ) (ht : 0 < τ) : SubG P (fun z => X z + Y z) (σ + τ) := by
  intro t
  let c := σ + τ
  let a := σ/c
  let b := τ/c
  let u := t*c/σ
  let v := t*c/τ
  have hc : 0 < c := by unfold c; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a+b = 1 := by unfold a b; rw [← add_div, div_self hc.ne']
  have hau : a*u = t := by unfold a u; field_simp
  have hbv : b*v = t := by unfold b v; field_simp
  have hu := h u
  have hv := g v
  rw [show u*σ = t*c by unfold u; field_simp] at hu
  rw [show v*τ = t*c by unfold v; field_simp] at hv
  rw [Law.mean_add]
  calc
    _ ≤ ∑ z, P.mass z * (a * exp (u*(X z - P.mean X)) +
                          b * exp (v*(Y z - P.mean Y))) := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg _)
      have he : t*(X z+Y z - (P.mean X + P.mean Y)) =
          a * (u*(X z - P.mean X)) + b * (v*(Y z - P.mean Y)) := by
        rw [← mul_assoc a, ← mul_assoc b, hau, hbv]
        ring
      rw [he]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ ≤ a * exp ((t*c)^2/2) + b * exp ((t*c)^2/2) := by
      simp only [mul_add, mul_left_comm (P.mass _) a, mul_left_comm (P.mass _) b,
        sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem SubG.round {A B : Ω → ℕ} (h : SubG P (fun z => (A z:ℝ)) σ)
    (hs : 0 < σ) (hr : ∀ x, |(B x : ℝ) - (A x : ℝ)/3| ≤ 2/3) :
    SubG P (fun z => (B z:ℝ)) (σ/3 + 2/3) := by
  let X := fun z => (A z:ℝ)/3
  let Y := fun z => (B z:ℝ)-X z
  have hX : SubG P X (σ/3) := by
    intro t
    have hm : P.mean X = P.mean (fun z => (A z:ℝ))/3 := by
      simp [Law.mean,X,Finset.sum_div,mul_div_assoc]
    rw [hm,show t*(σ/3) = (t/3)*σ by ring]
    refine le_trans (le_of_eq ?_) (h (t/3))
    refine sum_congr rfl fun z _ => ?_
    unfold X
    rw [show t*((A z:ℝ)/3-P.mean (fun z => (A z:ℝ))/3) =
       (t/3)*((A z:ℝ)-P.mean (fun z => (A z:ℝ))) by ring]
  have hY : SubG P Y (2/3) := by
    have hb := bounded_mgf (P:=P) (by norm_num : -((2:ℝ)/3) ≤ 2/3) Y (fun z => abs_le.mp (hr z))
    norm_num at hb ⊢
    exact hb
  simpa only [Y,add_sub_cancel] using hX.add hY (by positivity) (by norm_num)

private theorem tail_scale (hd : 1 ≤ d) :
    2 * exp (2*d) ≤ (2 : ℝ)^(-d) * exp (4*d) := by
  have hl : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = exp (Real.log 2 + 2*d) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ exp (Real.log 2 * (-d) + 4*d) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hl, hd]
    _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]

/-- An interval about the mean, intersected with the nonnegative integers.
    We use the convenient radius 2 σ √d and bound both exponential tails. -/
theorem SubG.window {A : Ω → ℕ} (h : SubG P (fun z => (A z : ℝ)) σ)
    (hs : 1/2 ≤ σ) (hd : 1 ≤ d) :
    ∃ b l : ℕ, (l : ℝ) ≤ 10*σ*Real.sqrt d ∧
      (∑ x : Ω with ¬(b ≤ A x ∧ A x ≤ b+l), P.mass x) ≤ (2 : ℝ)^(-d) := by
  have hs0 : 0 < σ := by linarith
  have hd0 : 0 < d := by linarith
  let μ := P.mean (fun x => (A x:ℝ))
  have hm : 0 ≤ μ := sum_nonneg (fun z _ => mul_nonneg (P.nonneg z) (Nat.cast_nonneg _))
  let y := ⌊μ⌋₊
  have hlow : (y:ℝ) ≤ μ := Nat.floor_le hm
  have hupp : μ < (y:ℝ)+1 := Nat.lt_floor_add_one μ
  let t := 2*√d/σ
  let R := ⌈2*σ*√d⌉₊
  have ht : 0 < t := by unfold t; positivity
  have ht2 : (t*σ)^2/2 = 2*d := by
    unfold t
    rw [div_mul_cancel₀ _ hs0.ne', mul_pow, Real.sq_sqrt hd0.le]
    ring
  have hR : 4*d ≤ t * (R : ℝ) := by
    calc
      _ = t * (2*σ*√d) := by
        unfold t
        field_simp
        nlinarith only [Real.sq_sqrt hd0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) ht.le
  refine ⟨y - R, R+R+1, ?_, ?_⟩
  · have hlarge : 1/2 ≤ σ*√d := hs.trans (le_mul_of_one_le_right hs0.le (Real.one_le_sqrt.mpr hd))
    have hr : (R : ℝ) < 2*σ*√d + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith only [hr, hlarge]
  · let S := univ.filter fun x => ¬(y - R ≤ A x ∧ A x ≤ y - R + (R+R+1))
    let f := fun x => exp (t * ((A x:ℝ) - μ)) + exp (-t * ((A x:ℝ) - μ))
    have hbad (x : Ω) (hx : x ∈ S) : exp (4*d) ≤ f x := by
      have he := (mem_filter.mp hx).2
      rcases (show A x + R < y ∨ y + R + 1 < A x by omega) with hxy | hyx
      · have hxy' : (A x : ℝ) + R < y := by exact_mod_cast hxy
        refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
        rw [neg_mul, ← mul_neg, neg_sub]
        exact hR.trans (mul_le_mul_of_nonneg_left (by linarith only [hxy',hlow]) ht.le)
      · have hyx' : (y : ℝ) + R + 1 < A x := by exact_mod_cast hyx
        refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
        exact hR.trans (mul_le_mul_of_nonneg_left (by linarith only [hyx',hupp]) ht.le)
    have hy : (∑ x, P.mass x * f x) ≤ 2 * exp (2*d) := by
      have hp := h t
      have hn := h (-t)
      rw [ht2] at hp
      rw [neg_mul,neg_sq,ht2] at hn
      rw [two_mul]
      simp only [f,mul_add,sum_add_distrib]
      exact add_le_add hp hn
    apply le_of_mul_le_mul_right _ (exp_pos (4*d))
    calc
      _ = ∑ x ∈ S, P.mass x * exp (4*d) := by rw [sum_mul]
      _ ≤ ∑ x ∈ S, P.mass x * f x :=
        sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hbad x hx) (P.nonneg x))
      _ ≤ ∑ x, P.mass x * f x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => mul_nonneg (P.nonneg _) (by unfold f; positivity))
      _ ≤ 2 * exp (2*d) := hy
      _ ≤ _ := tail_scale hd

#print axioms subG_bit
#print axioms SubG.round
#print axioms SubG.window
end RectangleRigidity.Parity
