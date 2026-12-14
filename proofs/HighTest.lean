import MatrixRigidity

/-! Normalize the sparse spanning vector test by the price of the target. -/
namespace RectangleRigidity
open Real

/-- Increasing the denominator preserves the normalized addition inequality.
    A summand of price at least T suffices on its own. Otherwise both
    normalized exponents are nonpositive and increase with the denominator. -/
private theorem high_normalize {a b T h Q : ℝ} (hh : 0 < h) (hQ : h ≤ Q)
    (hs : (2:ℝ)^(T/h) ≤ (2:ℝ)^(a/h) + (2:ℝ)^(b/h)) :
    1 ≤ (2:ℝ)^((a-T)/Q) + (2:ℝ)^((b-T)/Q) := by
  have hq := hh.trans_le hQ
  have big {x : ℝ} (hx : T ≤ x) : 1 ≤ (2:ℝ)^((x-T)/Q) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (div_nonneg (sub_nonneg.mpr hx) hq.le)
  have small {x : ℝ} (hx : x ≤ T) :
      (2:ℝ)^((x-T)/h) ≤ (2:ℝ)^((x-T)/Q) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact (div_le_div_iff₀ hh hq).mpr (mul_le_mul_of_nonpos_left hQ (sub_nonpos.mpr hx))
  rcases le_total T a with ha | ha
  · exact (big ha).trans (le_add_of_nonneg_right (by positivity))
  rcases le_total T b with hb | hb
  · exact (big hb).trans (le_add_of_nonneg_left (by positivity))
  apply le_trans _ (add_le_add (small ha) (small hb))
  rw [sub_div, sub_div b, Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2), ← add_div, one_le_div (by positivity)]
  exact hs

private theorem high_support {ι K : Type} [Field K] [Fintype ι] {n : ℝ}
    (hcard : (Fintype.card ι:ℝ) = (2:ℝ)^n) {P : Matrix ι ι K → ℝ → ℝ → ℝ} (hP : MatrixLaws P)
    {E : Matrix ι ι K} (hE : E ≠ 0) {w s : ℝ} (hw : 0 < w) (he : (nnz E:ℝ) ≤ s) :
    P E w 1 ≤ n + w*logb 2 s := by
  classical
  have hpos : 0 < nnz E := by
    have hn : ∃ x y, E x y ≠ 0 := by
      by_contra! hz
      exact hE (by ext x y; exact hz x y)
    obtain ⟨x,y,hxy⟩ := hn
    unfold nnz
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨x, Finset.mem_univ x, Finset.card_pos.mpr
        ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩⟩
  have hs := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast hpos : 0 < (nnz E:ℝ)) he
  have bound := hP.split E hE 0 1 w 0
  rw [zero_add, add_zero] at bound
  have hr := hP.upper E hE 0 1 le_rfl (by norm_num)
  rw [hcard,Real.logb_rpow (by norm_num) (by norm_num)] at hr
  norm_num at hr
  exact bound.trans (add_le_add hr ((hP.support E hE w hw.le).trans
    (mul_le_mul_of_nonneg_left hs hw.le)))

/-- For H = A + E, a price bound on A and an ordinary edit budget give
    the normalized lower test, including the two cases of a vanishing summand. -/
theorem real_price_test {ι K : Type} [Field K] [Fintype ι] {n : ℝ}
    (hcard : (Fintype.card ι:ℝ) = (2:ℝ)^n) {P : Matrix ι ι K → ℝ → ℝ → ℝ} (hP : MatrixLaws P)
    {H A : Matrix ι ι K} (hH : H ≠ 0) (hsat : Saturated P H n)
    {w r B s : ℝ} (hw : 0 < w) (hr : 0 < r) (_hB : 0 < B) (hs : 0 < s)
    (he : (edits H A:ℝ) ≤ s)
    (ha : A ≠ 0 → P A w 1 ≤ (w+Real.sqrt (1+w^2))*Real.logb 2 (r*(2:ℝ)^n) +
        2*w*Real.logb 2 B) :
    let Q := w+Real.sqrt (1+w^2)
    1 ≤ r*(2:ℝ)^(2*w*Real.logb 2 B/Q) +
      (2:ℝ)^((w*Real.logb 2 (s/(2:ℝ)^n) - n*(Real.sqrt (1+w^2)-1))/Q) := by
  intro Q
  let E := H-A
  let a := Q*logb 2 (r*(2:ℝ)^n) + 2*w*logb 2 B
  let b := (n:ℝ) + w*logb 2 s
  have hE : A+E = H := add_sub_cancel _ _
  have hb (hne : E ≠ 0) : P E w 1 ≤ b :=
    high_support hcard hP hne hw (by simpa only [E, nnz_sub] using he)
  have ht : P H w 1 = n*Q := by
    simpa only [Q, one_pow, add_comm (w^2)] using hsat w 1 hw (by norm_num)
  have hd : 0 < w+1 := by positivity
  have hQ : w+1 ≤ Q := add_le_add_right (Real.one_le_sqrt.mpr (by nlinarith)) _
  have hq := hd.trans_le hQ
  have mono {x y : ℝ} (h : x ≤ y) : (2:ℝ)^(x/(w+1)) ≤ (2:ℝ)^(y/(w+1)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right h hd.le)
  have hsum : (2:ℝ)^(n*Q/(w+1)) ≤ (2:ℝ)^(a/(w+1)) + (2:ℝ)^(b/(w+1)) := by
    rw [← ht]
    by_cases hz : A = 0
    · rw [hz,zero_add] at hE
      have h := hb (hE ▸ hH)
      rw [hE] at h
      exact (mono h).trans (le_add_of_nonneg_left (by positivity))
    by_cases hez : E = 0
    · rw [hez,add_zero] at hE
      rw [← hE]
      exact (mono (ha hz)).trans (le_add_of_nonneg_right (by positivity))
    have h := hP.sum A E hz hez (hE ▸ hH) w 1 hw (by norm_num)
    rw [hE] at h
    exact h.trans (add_le_add (mono (ha hz)) (mono (hb hez)))
  have h := high_normalize hd hQ hsum
  have hlog : logb 2 ((2:ℝ)^n) = n := by
    exact Real.logb_rpow (by norm_num) (by norm_num)
  have hleft : (a-n*Q)/Q = logb 2 r + 2*w*logb 2 B/Q := by
    unfold a
    rw [Real.logb_mul hr.ne' (by positivity), hlog]
    field_simp
    ring
  have hright : b-n*Q = w*logb 2 (s/(2:ℝ)^n) - n*(√(1+w^2)-1) := by
    unfold b Q
    rw [Real.logb_div hs.ne' (by positivity), hlog]
    ring
  rw [hleft, hright, Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_logb (by norm_num) (by norm_num) hr] at h
  exact h

theorem high_price_test {ι K : Type} [Field K] [Fintype ι] {n : ℕ}
    (hcard : Fintype.card ι = 2^n) {P : Matrix ι ι K → ℝ → ℝ → ℝ} (hP : MatrixLaws P)
    {H A : Matrix ι ι K} (hH : H ≠ 0) (hsat : Saturated P H n)
    {w r B s : ℝ} (hw : 0 < w) (hr : 0 < r) (_hB : 0 < B) (hs : 0 < s)
    (he : (edits H A:ℝ) ≤ s)
    (ha : A ≠ 0 → P A w 1 ≤ (w+Real.sqrt (1+w^2))*Real.logb 2 (r*(2:ℝ)^n) +
        2*w*Real.logb 2 B) :
    let Q := w+Real.sqrt (1+w^2)
    1 ≤ r*(2:ℝ)^(2*w*Real.logb 2 B/Q) +
      (2:ℝ)^((w*Real.logb 2 (s/(2:ℝ)^n) - n*(Real.sqrt (1+w^2)-1))/Q) := by
  have hc : (Fintype.card ι : ℝ) = (2:ℝ)^(n:ℝ) := by
    rw [hcard,Nat.cast_pow,Nat.cast_ofNat,Real.rpow_natCast]
  have h := real_price_test hc hP hH hsat hw hr _hB hs he
  rw [Real.rpow_natCast] at h
  exact h ha

#print axioms real_price_test
#print axioms high_price_test
end RectangleRigidity
