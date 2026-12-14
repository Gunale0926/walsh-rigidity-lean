import SparsePhase

/-! Price of the two sparse spanning families. All terms use one fixed
    spectral placement, including their Kronecker product. -/
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace RectangleRigidity
open Matrix Finset Real
open scoped Classical Kronecker
noncomputable section
variable {ι K : Type} [Field K] [Fintype ι] {P : SpectralPlacementPrices K Plane}

private theorem fullOnes_bound (hP : FourierPlaneLaws P)
    {d : ℕ} (hd : 0 < d) {w : ℝ} (hw : 0 < w) :
    fullOnes d K ≠ 0 ∧
    rectanglePrice (fourierPhasePrice P) (fullOnes d K) w 1 ≤ 2*w*logb 2 d := by
  let J := fullOnes d K
  have hJ : J ≠ 0 := by
    intro he
    have h := congrFun (congrFun he ⟨0,hd⟩) ⟨0,hd⟩
    exact one_ne_zero h
  have hnnz : nnz J = d^2 := by simp [nnz,J,fullOnes,pow_two]
  have hJr : J.rank ≤ 1 := by
    have he : J = Matrix.vecMulVec (fun _ => (1:K)) (fun _ => 1) := by
      ext; simp [J,fullOnes,Matrix.vecMulVec]
    rw [he]
    exact Matrix.rank_vecMulVec_le _ _
  have hr : Real.logb 2 (J.rank:ℝ) = 0 := by
    rcases (show J.rank = 0 ∨ J.rank = 1 by omega) with h|h <;> simp [h]
  have law := spectral_matrix_laws (ι:=Fin d) P hP
  have h := (law.split J hJ w 0 0 1).trans
    (add_le_add (law.support J hJ w hw.le) (law.rank J hJ 1 (by norm_num)))
  rw [add_zero,zero_add,hr,hnnz,Nat.cast_pow,Real.logb_pow] at h
  refine ⟨hJ,h.trans_eq ?_⟩
  push_cast
  ring

theorem sparse_price (hP : FourierPlaneLaws P) {b d : ℕ}
    (X Y : Matrix ι (Fin b) K) (M : Matrix (Fin b) (Fin b) K)
    (hX : ∀ j, (univ.filter fun i => X i j ≠ 0).card ≤ d)
    (hY : ∀ j, (univ.filter fun i => Y i j ≠ 0).card ≤ d)
    (hA : X*M*Yᵀ ≠ 0) {w R B : ℝ} (hw : 0 < w) (hb : (b:ℝ) ≤ R) (hd : (d:ℝ) ≤ B) :
    rectanglePrice (fourierPhasePrice P) (X*M*Yᵀ) w 1 ≤
      (w+√(1+w^2))*logb 2 R + 2*w*logb 2 B := by
  have hM : M ≠ 0 := by rintro rfl; simp at hA
  have hb' : 0 < b := by
    by_contra! hz
    exact hM (by ext i; exact False.elim (by have := i.isLt;omega))
  have hd' : 0 < d := by
    by_contra! hz
    have he : X = 0 := by
      ext i j
      by_contra hn
      exact Nat.not_lt_of_ge ((hX j).trans hz)
        (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
    simp [he] at hA
  obtain ⟨hne,hD⟩ := fullOnes_bound hP hd' hw
  have h := placed_price_mono P (rectangleSites w 1) (sparse_phase_restricts X Y M hX hY)
  have hp : rectanglePrice (fourierPhasePrice P) (X*M*Yᵀ) w 1 ≤
      fourierPhasePrice P (M ⊗ₖ fullOnes d K) (rectangleSites w 1) := h
  rw [fourierPhasePrice_kronecker P _ M _ hM hne] at hp
  have hu := (spectral_matrix_laws P hP).upper M hM w 1 hw.le (by norm_num)
  rw [Fintype.card_fin,one_pow,add_comm (w^2),mul_comm (logb 2 (b:ℝ))] at hu
  refine hp.trans (add_le_add (hu.trans ?_) (hD.trans ?_))
  · exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hb) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hd) (by positivity)

#print axioms sparse_price
end
end RectangleRigidity
