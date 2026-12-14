import WalshTable
import RectangleRigidity
import OAI.LinearAlgebra.FiniteFourier.CharacterSaturation
import OAI.LinearAlgebra.FiniteFourier.PhaseRegroup
import OAI.LinearAlgebra.FiniteFourier.PhaseValueLaws
import OAI.LinearAlgebra.FiniteFourier.RectangleWidth

/-! The matrix inequalities and saturation follow from one spectral assignment. -/
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace RectangleRigidity
noncomputable section
open scoped Classical

variable {ι K : Type} [Fintype ι] [Field K]

theorem spectral_matrix_laws (P : SpectralPlacementPrices K Plane) (hP : FourierPlaneLaws P) :
    MatrixLaws (fun M : Matrix ι ι K => rectanglePrice (fourierPhasePrice P) M) where
  split M _ L W l w :=
    rectanglePrice_subadd (P := fourierPhasePrice P) (M := M)
      (hP.sublinear (phaseRaw M)).add_le L W l w
  upper M _ L W hL _ := by
    rw [mul_comm (Real.logb 2 _)]
    exact rectanglePrice_le_of_common_labels (P := fourierPhasePrice P) (M := M)
      hL (phaseCommonLabel_le P hP.flat M rfl)
  support M _ L hL := (fourierPhasePrice_width_zero P M hL).le
  rank M _ W hW := (fourierPhasePrice_height_zero P M hW).le
  sum A E ha he hne L W hL hW := by
    obtain ⟨φ, hφ⟩ := exists_rectangle_point_of_flat_law P hP.flat
      (s := L/2) (c := W/2) (by positivity) (by positivity)
    have hp := phasePointValue_add_le φ A E
    unfold phasePointValue at hp
    rw [hφ ι ι (A+E), hφ ι ι A, hφ ι ι E] at hp
    simpa only [rectangleValue, ite_eq_right hne, ite_eq_right ha, ite_eq_right he,
      show 2*(L/2)=L by ring, show 2*(W/2)=W by ring,
      show 2*(W/2+L/2)=L+W by ring] using hp

theorem walsh_saturation (P : SpectralPlacementPrices (ZMod 3) Plane)
    (hP : FourierPlaneLaws P) {n : ℕ} (hn : 0 < n) :
    Saturated (fun M => rectanglePrice (fourierPhasePrice P) M)
      (walsh n (ZMod 3)) n := by
  intro L W hL _
  have hp := enumerated_fourier_rectanglePrice P hP (cube_admissible hn)
    (walshEquiv hn) (L := L) (W := W) hL.le
  have hc : Fintype.card (Bits n) = 2^n := by simp [Bits, ZMod.card]
  rw [character_table_eq_walsh hn, hc, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one] at hp
  exact hp.trans (mul_comm _ _)

def WalshRigidity : Prop :=
  ∀ {n : ℕ}, 100 ≤ n → ∀ A : Matrix (Bits n) (Bits n) (ZMod 3),
    (A.rank : ℝ) ≤ (2:ℝ) ^ (Real.sqrt n) →
    4^n < 512 * edits (walsh n (ZMod 3)) A

theorem walsh_rigidity_of_fourier_plane (P : SpectralPlacementPrices (ZMod 3) Plane)
    (hP : FourierPlaneLaws P) : WalshRigidity := by
  intro n hn A
  have hne : walsh n (ZMod 3) ≠ 0 := by
    intro h
    have h' := congrArg (fun M : Matrix (Bits n) (Bits n) (ZMod 3) => M 0 0) h
    simp [walsh] at h'
  exact matrix_rigidity (spectral_matrix_laws P hP) hn
    (by simp [Bits, ZMod.card]) _ A hne (walsh_saturation P hP (n := n) (by omega))

def IPRigidity : Prop :=
  ∀ {n : ℕ}, 100 ≤ n → ∀ A : Matrix (Bits n) (Bits n) (ZMod 3),
    (A.rank : ℝ) + 1 ≤ (2:ℝ) ^ (Real.sqrt n) →
    4^n < 512 * edits (bitIP n (ZMod 3)) A

theorem rigidity_of_fourier_plane (P : SpectralPlacementPrices (ZMod 3) Plane)
    (hP : FourierPlaneLaws P) : IPRigidity := by
  intro n hn
  exact bitIP_rigidity (spectral_matrix_laws P hP) hn
    (walsh_saturation P hP (n := n) (by omega))

#print axioms rigidity_of_fourier_plane
end
end RectangleRigidity
