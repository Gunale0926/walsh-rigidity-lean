import AbelianSym
import SparseFactor
import TrimSparse
import OAI.LinearAlgebra.FiniteFourier.Transform

/-! Two-sided sparse factors for a full character table. The enumeration
    of the rows is arbitrary and need not preserve the group operation. -/
open OAI.LinearAlgebra.FiniteFourier
namespace RectangleRigidity
open Matrix
noncomputable section
open scoped Classical
variable {K G : Type} [Field K] [AddCommGroup G] [Fintype G]

namespace AbelianSym

private def rowShifts (e : G ≃ Character G K) : Shifts G where
  move a := (e.trans (Equiv.mulLeft (e a))).trans e.symm
  comm a b := by simp; exact _root_.mul_comm (e a) (e b)
  comp a b x := by simp; exact _root_.mul_left_comm (e b) (e a) (e x)

private def colShifts (G : Type) [AddCommGroup G] : Shifts G where
  move a := Equiv.addLeft a
  comm a b := add_comm a b
  comp a b x := by simp [add_left_comm]

def enumerated (h : Admissible G K) (e : G ≃ Character G K) :
    Pairing ((fourierMatrix G K).submatrix e id) where
  row := rowShifts e
  col := colShifts G
  rows a b x := by simp [rowShifts, fourierMatrix]
  cols a b x := by simp [colShifts, fourierMatrix]
  nz a b := Units.ne_zero _
  dual := (inverseFourierMatrix G K).submatrix id e
  left := by
    rw [Matrix.submatrix_mul_equiv, inverse_mul_fourier G K h, Matrix.submatrix_id_id]
  right := by
    change (fourierMatrix G K).submatrix e (Equiv.refl G) *
      (inverseFourierMatrix G K).submatrix (Equiv.refl G) e = _
    rw [Matrix.submatrix_mul_equiv, fourier_mul_inverse G K h, Matrix.submatrix_one_equiv]

end AbelianSym

/-- The sparse families for the fixed-fraction bound of Section 5.
    Trimming and both applications of the rank-growth lemma use one field. -/
theorem abelian_trim_factors [Infinite K] (h : Admissible G K) (e : G ≃ Character G K)
    {α s D : ℝ} {l : ℕ} (hD : 0 < D)
    (hcontract : (Fintype.card G : ℝ) * (2*(α + 2*s/((Fintype.card G : ℝ)*D)))^l < 1)
    (A₀ : Matrix G G K)
    (hr : (A₀.rank : ℝ) ≤ α*(Fintype.card G : ℝ))
    (hs : (edits ((fourierMatrix G K).submatrix e id) A₀ : ℝ) ≤ s) :
    ∃ (b d : ℕ) (X Y : Matrix G (Fin b) K) (M : Matrix (Fin b) (Fin b) K),
      (b : ℝ) ≤ (2*(α + 2*s/((Fintype.card G : ℝ)*D)))*(Fintype.card G : ℝ) ∧
      (d : ℝ) ≤ 2*(l : ℝ)*D ∧
      (∀ j, (Finset.univ.filter fun i => X i j ≠ 0).card ≤ d) ∧
      (∀ j, (Finset.univ.filter fun i => Y i j ≠ 0).card ≤ d) ∧
      (edits ((fourierMatrix G K).submatrix e id) (X*M*Yᵀ) : ℝ) ≤ s := by
  let F := (fourierMatrix G K).submatrix e id
  let H : AbelianSym.Pairing F := AbelianSym.enumerated h e
  obtain ⟨A,hA,he,hcol,hrow⟩ := trim_sparse F A₀ hD hs
  let N := (Fintype.card G : ℝ)
  let q := 2*(α + 2*s/(N*D))
  have hN : 0 < N := by unfold N; positivity
  have hb : 2*(A.rank : ℝ) ≤ q*N := by
    have hc : q*N = 2*(α*N + 2*s/D) := by unfold q; field_simp
    rw [hc]
    exact mul_le_mul_of_nonneg_left (hA.trans (add_le_add_left hr _)) (by norm_num)
  have hsize : (A.rank : ℝ) ≤ N := by unfold N; exact_mod_cast A.rank_le_card_width
  have hl : (A.rank : ℝ) * (2*A.rank/N)^l < 1 := by
    refine lt_of_le_of_lt ?_ hcontract
    exact mul_le_mul hsize (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hN).mpr hb) _)
      (by positivity) hN.le
  obtain ⟨X,C,hX,hx⟩ := H.sparse_columns A hcol hl
  have hrow' (j : G) :
      (Finset.univ.filter fun i => (Fᵀ - Aᵀ) i j ≠ 0).card ≤ ⌊D⌋₊ := hrow j
  have hl' : (Aᵀ.rank : ℝ) * (2*Aᵀ.rank/N)^l < 1 := by rwa [Matrix.rank_transpose]
  have hy' := H.transpose.sparse_columns Aᵀ hrow' hl'
  rw [Matrix.rank_transpose] at hy'
  obtain ⟨Y,R,hY,hy⟩ := hy'
  obtain ⟨M,hM⟩ := two_sided_factor hX hY
  refine ⟨2*A.rank, 2*l*⌊D⌋₊, X, Y, M, ?_, ?_, hx, hy, ?_⟩
  · push_cast
    exact hb
  · push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hD.le) (by positivity)
  · rwa [← hM]

#print axioms AbelianSym.enumerated
#print axioms abelian_trim_factors
end
end RectangleRigidity
