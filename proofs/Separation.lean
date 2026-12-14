import FromEveryField
import PSPACE

/-! Strict containment for the rectangle-tree definitions in Hierarchy and PSPACE. -/
namespace RectangleRigidity
open Formula

theorem IP_separation : PSPACEcc IP ∧ ¬ PHcc IP :=
  ⟨IP_in_PSPACEcc, IP_not_in_PHcc⟩

theorem PHcc_ssubset_PSPACEcc :
    { f : (n : ℕ) → Bits n → Bits n → Prop | PHcc f } ⊂
    { f : (n : ℕ) → Bits n → Bits n → Prop | PSPACEcc f } := by
  constructor
  · intro f hf
    exact PHcc_subset_PSPACEcc f hf
  · intro h
    exact IP_not_in_PHcc (h (show IP ∈ { f : (n : ℕ) → Bits n → Bits n → Prop | PSPACEcc f }
      from IP_in_PSPACEcc))

#print axioms IP_separation
#print axioms PHcc_ssubset_PSPACEcc
end RectangleRigidity
