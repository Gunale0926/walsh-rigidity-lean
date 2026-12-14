import AbelianSymFactors
import ExplicitThreshold
import HighTest
import SparsePrice
import TableExtension

/-! Explicit lower bound up to half rank for every split character table. -/
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace RectangleRigidity
open Matrix Real
open scoped Classical
noncomputable section

variable {G K : Type} [AddCommGroup G] [Fintype G] [Field K] {ε m : ℝ}

private theorem table_test [Infinite K] (h : Admissible G K) (e : G ≃ Character G K)
    (hm : logb 2 (Fintype.card G:ℝ) = m)
    {α s D w : ℝ} {l : ℕ} (ha : 0 < α) (hs : 0 < s) (hD : 0 < D) (hl : 0 < l)
    (hw : 0 < w)
    (ht : let N := (2:ℝ)^m
          let r := 2*(α+2*s/(N*D))
          let Q := w+√(1+w^2)
          r*(2:ℝ)^(2*w*logb 2 (2*(l:ℝ)*D)/Q) +
            (2:ℝ)^((w*logb 2 (s/N)-m*(√(1+w^2)-1))/Q) < 1 ∧ N*r^l < 1)
    (A : Matrix G G K) (hr : (A.rank:ℝ) ≤ α*(Fintype.card G:ℝ)) :
    s < (edits ((fourierMatrix G K).submatrix e id) A : ℝ) := by
  by_contra! he
  have hc : (Fintype.card G:ℝ) = (2:ℝ)^m := by
    rw [← hm, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have contraction := ht.2
  rw [← hc] at contraction
  obtain ⟨b,d,X,Y,M,hb,hd,hX,hY,hE⟩ := abelian_trim_factors h e hD contraction A hr he
  rw [hc] at hb
  obtain ⟨Z,hZ⟩ := matrix_spectral_plane K
  let P := tangentPlane Z
  have hP : FourierPlaneLaws P := tangentPlane_fourierPlaneLaws Z hZ
  have hH : (fourierMatrix G K).submatrix e id ≠ 0 := by
    intro hz
    have heq := congrFun (congrFun hz (e.symm 1)) 0
    simp [fourierMatrix] at heq
  have sat : Saturated (fun T => rectanglePrice (fourierPhasePrice P) T)
      ((fourierMatrix G K).submatrix e id) m := by
    intro L W hL _
    have hx := enumerated_fourier_rectanglePrice P hP h e (L:=L) (W:=W) hL.le
    rw [hm] at hx
    exact hx.trans (mul_comm _ _)
  apply not_le_of_gt ht.1
  exact real_price_test hc (spectral_matrix_laws P hP) hH sat hw
    (by positivity) (by positivity) hs hE
    (fun hA => sparse_price hP X Y M hX hY hA hw hb hd)

/-- Theorem 5.4, with no infinitude requirement on the coefficient field. -/
theorem fixed_table (h : Admissible G K) (e : G ≃ Character G K)
    (hm : logb 2 (Fintype.card G:ℝ) = m) (hε : 0 < ε) (hε' : ε < 1)
    (hsize : 16*logb 2 (4/ε) ≤ m)
    (A : Matrix G G K) (hr : (A.rank:ℝ) ≤ ((1-ε)/2)*(Fintype.card G:ℝ)) :
    ε^2 * (Fintype.card G:ℝ)/(32*m) * (2:ℝ)^((ε/16)*√(m/logb 2 (4/ε))) <
      (edits ((fourierMatrix G K).submatrix e id) A : ℝ) := by
  obtain ⟨h',e',B,hB,he⟩ := extend_table h e A
  obtain ⟨D,hD,l,hl,w,hw,ht⟩ := explicit_threshold hε hε' hsize
  have hx : 0 < logb 2 (4/ε) :=
    Real.logb_pos (by norm_num) ((one_lt_div hε).mpr (by linarith))
  have hp : 0 < m := by linarith
  have hc : (Fintype.card G:ℝ) = (2:ℝ)^m := by
    rw [← hm, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [← he,hc]
  exact table_test h' e' hm (show 0 < (1-ε)/2 by linarith) (by positivity)
    hD hl hw ht B (by rwa [hB])

#print axioms fixed_table
end
end RectangleRigidity
