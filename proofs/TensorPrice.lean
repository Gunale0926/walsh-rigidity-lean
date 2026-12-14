import SparsePrice
import TensorSpanning
import TensorLimit

/-! The tensor cover of Lemma 6.1. The same placement is used at every power. -/
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace RectangleRigidity.TensorCover
open Matrix Real PauliLift
open scoped Classical Kronecker
noncomputable section
variable {K : Type} [Field K] {n : ℕ} {P : SpectralPlacementPrices K Plane}

theorem rank_positive {A : Square n K} (ha : A ≠ 0) : 0 < A.rank := by
  by_contra! h
  have hh := Submodule.finrank_eq_zero.mp (show Module.finrank K
    (LinearMap.range A.mulVecLin) = 0 from Nat.eq_zero_of_le_zero h)
  apply ha
  apply Matrix.toLin'.injective
  rw [map_zero, Matrix.toLin'_apply']
  exact LinearMap.range_eq_bot.mp hh

theorem power_ne {A : Square n K} (ha : A ≠ 0) (p : ℕ) : power A p ≠ 0 := by
  have hr : 0 < (power A p).rank := by rw [power_rank]; exact pow_pos (rank_positive ha) _
  intro h
  rw [h,Matrix.rank_zero] at hr
  exact lt_irrefl 0 hr

private theorem join_price {m : ℕ} (A : Square m K) (B : Square n K) (ha : A ≠ 0) (hb : B ≠ 0)
    (w : ℝ) :
    rectanglePrice (fourierPhasePrice P) (join A B) w 1 =
      rectanglePrice (fourierPhasePrice P) A w 1 + rectanglePrice (fourierPhasePrice P) B w 1 := by
  unfold join rectanglePrice
  rw [fourierPhasePrice_reindex, fourierPhasePrice_kronecker P _ A B ha hb]

theorem power_price (P : SpectralPlacementPrices K Plane) {A : Square n K}
    (ha : A ≠ 0) (p : ℕ) (w : ℝ) :
    rectanglePrice (fourierPhasePrice P) (power A p) w 1 =
      (p+1:ℝ)*rectanglePrice (fourierPhasePrice P) A w 1 := by
  induction p with
  | zero => rw [Nat.cast_zero,zero_add,one_mul]; rfl
  | succ p ih =>
    change rectanglePrice (fourierPhasePrice P) (join (power A p) A) w 1 = _
    rw [join_price _ _ (power_ne ha p) ha, ih, Nat.cast_succ]
    ring

/-- Apply the sparse-factor price bound at each positive power, then
    divide by the tensor exponent. The transpose uses an independent cover. -/
theorem tensor_price (hK : ringChar K ≠ 2) (hP : FourierPlaneLaws P)
    {A : Square n K} (ha : A ≠ 0) (hr : (A.rank:ℝ) < (2:ℝ)^n)
    {D w : ℝ} (hD : 0 < D) (hw : 0 < w)
    (hc : ∀ j, weight ((walsh n K-A).col j) ≤ ⌊D⌋₊)
    (hrw : ∀ j, weight ((walsh n K-Aᵀ).col j) ≤ ⌊D⌋₊) :
    rectanglePrice (fourierPhasePrice P) A w 1 ≤
      (w+√(1+w^2))*logb 2 (2*(A.rank:ℝ)/(1-A.rank/(2:ℝ)^n)) + 2*w*logb 2 (2*D) := by
  apply tensor_limit (one_le_pow₀ (by norm_num)) (by exact_mod_cast rank_positive ha)
    hr (by positivity)
  intro p l hcontract
  obtain ⟨X,C,hX,hx⟩ := tensor_columns hK A hc hcontract
  have hy' := tensor_columns hK Aᵀ hrw (p:=p) (l:=l) (by rwa [Matrix.rank_transpose])
  rw [Matrix.rank_transpose, power_transpose] at hy'
  obtain ⟨Y,R,hY,hy⟩ := hy'
  obtain ⟨M,hM⟩ := two_sided_factor hX hY
  have hb : ((l*(2*A.rank)^(p+1) : ℕ):ℝ) = (l:ℝ)*(2*(A.rank:ℝ))^(p+1) := by push_cast; rfl
  have hd : (((2*⌊D⌋₊)^(p+1) : ℕ):ℝ) ≤ (2*D)^(p+1) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.floor_le hD.le) (by norm_num)) _
  rw [← power_price P ha p w,hM]
  have hne := power_ne ha p
  rw [hM] at hne
  apply (sparse_price hP X Y M hx hy hne hw hb.le hd).trans_eq
  rw [Real.logb_pow]
  push_cast
  ring

#print axioms power_price
#print axioms tensor_price
end
end RectangleRigidity.TensorCover
