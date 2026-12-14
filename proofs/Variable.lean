import FromEveryField

/-! The two bounds of Theorem 3.1 for full character tables and the finite
    rank-versus-support curve, all for a single choice of spectral prices. -/
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace RectangleRigidity
open RigidityCurve
noncomputable section
open scoped Classical

variable {K G : Type} [Field K] [AddCommGroup G] [Fintype G]

/-- A price assignment giving the two scalar bounds for any approximation
    of the given character table. Column and row labels are indexed by G. -/
theorem abelian_prices (h : Admissible G K) (e : G ≃ Character G K)
    {m : ℝ} (hm : Real.logb 2 (Fintype.card G : ℝ) = m) :
    ∃ P : Matrix G G K → ℝ → ℝ → ℝ,
      MatrixLaws P ∧ (fourierMatrix G K).submatrix e id ≠ 0 ∧
      Saturated P ((fourierMatrix G K).submatrix e id) m := by
  obtain ⟨Q,hQ⟩ := matrix_spectral_plane K
  let R := tangentPlane Q
  have hR : FourierPlaneLaws R := tangentPlane_fourierPlaneLaws Q hQ
  refine ⟨_, spectral_matrix_laws R hR, ?_, ?_⟩
  · intro hz
    have he := congrFun (congrFun hz (e.symm 1)) 0
    simp [fourierMatrix] at he
  · intro L W hL _
    have hs := enumerated_fourier_rectanglePrice R hR h e (L := L) (W := W) hL.le
    rw [hm] at hs
    exact hs.trans (mul_comm _ _)

theorem abelian_tradeoff (h : Admissible G K) (e : G ≃ Character G K)
    {a m : ℝ} (hm : Real.logb 2 (Fintype.card G : ℝ) = m)
    (ha : 1 ≤ a) (ha' : 10*a ≤ Real.sqrt m)
    (A : Matrix G G K) (hrank : (A.rank : ℝ) ≤ (2:ℝ) ^ (a * Real.sqrt m)) :
    (2:ℝ) ^ (2*m - 9*a^2) <
      (edits ((fourierMatrix G K).submatrix e id) A : ℝ) := by
  obtain ⟨P,hP,hF,hs⟩ := abelian_prices h e hm
  exact matrix_low hP hm ha ha' _ A hF hs hrank

theorem abelian_high_tradeoff (h : Admissible G K) (e : G ≃ Character G K)
    {a m : ℝ} (hm : Real.logb 2 (Fintype.card G : ℝ) = m)
    (ha : 1 ≤ a) (ha' : 10*a ≤ Real.sqrt m)
    (A : Matrix G G K) (hrank : (A.rank : ℝ) ≤ (2:ℝ) ^ (m - 9*a^2)) :
    (2:ℝ) ^ (m + a * Real.sqrt m) <
      (edits ((fourierMatrix G K).submatrix e id) A : ℝ) := by
  obtain ⟨P,hP,hF,hs⟩ := abelian_prices h e hm
  exact matrix_high hP hm ha ha' _ A hF hs hrank

theorem abelian_curve (h : Admissible G K) (e : G ≃ Character G K)
    {m p q : ℝ} (hm : Real.logb 2 (Fintype.card G : ℝ) = m)
    (hm0 : 0 < m) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (A : Matrix G G K) (hrank : (A.rank : ℝ) ≤ (2:ℝ) ^ (m*p))
    (hedits : (edits ((fourierMatrix G K).submatrix e id) A : ℝ) ≤ (2:ℝ) ^ (m*(1+q))) :
    Real.sqrt (1-p^2) - Real.sqrt (8*Real.sqrt 2/m) ≤ q ∧
    Real.sqrt (1-q^2) - Real.sqrt (8*Real.sqrt 2/m) ≤ p := by
  obtain ⟨P,hP,hF,hs⟩ := abelian_prices h e hm
  apply finite_curve hm0 hp hq
  intro _
  exact price_to_test (matrix_price_bounds hP hm hm0.le hp hq _ A hF hs hrank hedits)

#print axioms abelian_tradeoff
#print axioms abelian_high_tradeoff
#print axioms abelian_curve
end
end RectangleRigidity
