import Variable
import TrimSparseField

/-! Passing an enumerated character table and an approximating matrix to an
    algebraic closure. The enumeration extends entrywise, as in OpenAI/math,
    FiniteFourier/CharacterExtension.lean. -/
open OAI.LinearAlgebra.FiniteFourier
namespace RectangleRigidity
noncomputable section
variable {G K : Type} [AddCommGroup G] [Fintype G] [Field K]

theorem extend_table (h : Admissible G K) (e : G ≃ Character G K) (A : Matrix G G K) :
    Admissible G (AlgebraicClosure K) ∧
    ∃ (e' : G ≃ Character G (AlgebraicClosure K)) (A' : Matrix G G (AlgebraicClosure K)),
      A'.rank = A.rank ∧
      edits ((fourierMatrix G (AlgebraicClosure K)).submatrix e' id) A' =
        edits ((fourierMatrix G K).submatrix e id) A := by
  classical
  let f := algebraMap K (AlgebraicClosure K)
  have h' : Admissible G (AlgebraicClosure K) := by
    obtain ⟨hN,z,hz⟩ := h
    exact ⟨by simpa only [map_natCast,map_zero] using f.injective.ne hN,
      f z,hz.map_of_injective f.injective⟩
  let t : G → Character G (AlgebraicClosure K) :=
    fun g => (Units.map f.toMonoidHom).comp (e g)
  have hi : Function.Injective t := by
    intro a b he
    apply e.injective
    apply DFunLike.ext
    intro g
    exact Units.map_injective (f:=f.toMonoidHom) f.injective (DFunLike.congr_fun he g)
  let e' := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,(card_character G _ h').symm⟩)
  refine ⟨h',e',A.map f,rank_over_field f A,?_⟩
  have hm : (fourierMatrix G (AlgebraicClosure K)).submatrix e' id =
      ((fourierMatrix G K).submatrix e id).map f := rfl
  rw [hm]
  unfold edits
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.filter_congr
  intro j _
  exact not_congr f.injective.eq_iff

#print axioms extend_table
end
end RectangleRigidity
