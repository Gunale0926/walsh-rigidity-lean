import TensorPrice
import TensorBudget
import TrimSparse
import TrimSparseField
import HighTest
import WalshAnyField

/-! Lemma 6.1 at Walsh matrices and the trimming step of Proposition 6.2. -/
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace RectangleRigidity
open Matrix Real PauliLift
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {n : ℕ}

private theorem ratio_mono {R N ρ : ℝ} (hN : 0 < N) (hr : 0 < R) (h : R ≤ ρ*N)
    (hρ : ρ < 1) : 2*R/(1-R/N) ≤ (2*ρ/(1-ρ))*N := by
  have h' : R/N ≤ ρ := (div_le_iff₀ hN).mpr h
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

/-- At a fixed upper bound ρ on the rank fraction, use the product
    cover on the nonzero summand. No tensor power of the error is needed. -/
theorem walsh_tensor_test [Infinite K] (hK : ringChar K ≠ 2) (hn : 0 < n)
    {A : Matrix (Bits n) (Bits n) K} {ρ D w s : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hD : 0 < D) (hw : 0 < w) (hs : 0 < s)
    (hr : (A.rank : ℝ) ≤ ρ*(2:ℝ)^n) (he : (edits (walsh n K) A : ℝ) ≤ s)
    (hc : ∀ j, weight ((walsh n K-A).col j) ≤ ⌊D⌋₊)
    (hrw : ∀ j, weight ((walsh n K-Aᵀ).col j) ≤ ⌊D⌋₊) :
    let Q := w+√(1+w^2)
    1 ≤ (2*ρ/(1-ρ))*(2:ℝ)^(2*w*logb 2 (2*D)/Q) +
      (2:ℝ)^((w*logb 2 (s/(2:ℝ)^n) - n*(√(1+w^2)-1))/Q) := by
  obtain ⟨Z,hZ⟩ := matrix_spectral_plane K
  let P := tangentPlane Z
  have hP : FourierPlaneLaws P := tangentPlane_fourierPlaneLaws Z hZ
  have hcard : Fintype.card (Bits n) = 2^n := by simp [Bits,ZMod.card]
  have hH : walsh n K ≠ 0 := by
    intro eq
    have h := congrFun (congrFun eq 0) 0
    simp [walsh] at h
  have sat : Saturated (fun A => rectanglePrice (fourierPhasePrice P) A) (walsh n K) n := by
    intro L W hL _
    have h := enumerated_fourier_rectanglePrice P hP (WalshAnyField.cube_admissible hK hn)
      (WalshAnyField.walshEquiv hK hn) (L:=L) (W:=W) hL.le
    rw [WalshAnyField.character_table_eq_walsh,hcard,Nat.cast_pow,Nat.cast_ofNat,
      Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at h
    exact h.trans (mul_comm _ _)
  have hgap : 0 < 1-ρ := by linarith
  apply high_price_test hcard (spectral_matrix_laws P hP) hH sat hw
    (show 0 < 2*ρ/(1-ρ) by positivity)
    (show 0 < 2*D by positivity) hs he
  intro ha
  have hN : 0 < (2:ℝ)^n := by positivity
  have hn' := hr.trans_lt (mul_lt_of_lt_one_left hN hρ')
  apply (TensorCover.tensor_price hK hP ha hn' hD hw hc hrw).trans
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  have hpos : 0 < (A.rank : ℝ) := by exact_mod_cast TensorCover.rank_positive ha
  have hpos' : 0 < 1-A.rank/(2:ℝ)^n := sub_pos.mpr ((div_lt_one hN).mpr hn')
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (ratio_mono hN hpos hr hρ')

private theorem tensor_infinite [Infinite K] (hK : ringChar K ≠ 2) : TensorBudget K := by
  intro n α c b L hn hα hρ' hL htest A₀ hr
  by_contra! he
  let t := √(n:ℝ)
  let ρ := α + 2/(2:ℝ)^b
  let D := (2:ℝ)^(b+c*t)
  let s := (2:ℝ)^n*(2:ℝ)^(c*t)
  have hD : 0 < D := by unfold D; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  have ht : 0 < t := by unfold t; positivity
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨A,ha,hE,hcol,hrow⟩ := trim_sparse (walsh n K) A₀ hD (s:=s) he
  have hr' : (A.rank:ℝ) ≤ ρ*(2:ℝ)^n := by
    apply (ha.trans (add_le_add_left hr _)).trans_eq
    unfold D ρ s
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    field_simp
  have hrow' (j : Bits n) :
      (Finset.univ.filter fun i => (walsh n K - Aᵀ) i j ≠ 0).card ≤ ⌊D⌋₊ := by
    simpa only [Matrix.sub_apply, Matrix.transpose_apply, WalshSym.symm K j] using! hrow j
  have h := walsh_tensor_test hK hn hρ hρ' hD (show 0 < L/t by positivity) hs hr' hE hcol hrow'
  have hd : logb 2 (2*D) = 1+b+c*t := by
    rw [Real.logb_mul (by norm_num) hD.ne',Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),
      Real.logb_rpow (by norm_num) (by norm_num),add_assoc]
  have he' : logb 2 (s/(2:ℝ)^n) = c*t := by
    unfold s
    rw [mul_div_cancel_left₀ _ (by positivity),Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hd,he'] at h
  exact not_le_of_gt htest h

theorem tensor_budget (hK : ringChar K ≠ 2) : TensorBudget K := by
  intro n α c b L hn hα hρ hL htest A hr
  obtain ⟨B,hB,he⟩ := walsh_algebraic_closure A
  rw [← he]
  exact tensor_infinite (closure_char_ne_two hK) hn hα hρ hL htest B (by rwa [hB])

#print axioms walsh_tensor_test
#print axioms tensor_budget
end
end RectangleRigidity
