import FiniteWitness
import OAI.LinearAlgebra.SpectralBooks.EveryField

/-! Close the sole remaining geometric premise by the upstream every-field theorem. -/
open OAI.LinearAlgebra.SpectralBooks
namespace RectangleRigidity

theorem walsh_matrix_rigidity : WalshRigidity :=
  walsh_of_witness (nonTreeWireMetric_every_field (ZMod 3))

theorem bit_matrix_rigidity : IPRigidity :=
  rigidity_of_witness (nonTreeWireMetric_every_field (ZMod 3))

theorem inner_product_separation : ¬Formula.InPH (fun n => bitIP n (ZMod 3)) :=
  outside_of_rigidity bit_matrix_rigidity

theorem IP_not_in_PHcc : ¬Formula.PHcc Formula.IP :=
  Formula.IP_of_not_InPH inner_product_separation

open Filter

/-- Even with no alternation restriction, every fixed exponent and depth
    fail at all sufficiently large lengths. No complexity class abbreviation. -/
theorem eventual_rectangle_lower_bound (c h : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 1 ≤ s → s ≤ 2^((Nat.log 2 n)^c) →
      ¬Formula.RectTree (Fin n → ZMod 2) s h
        (fun x y => (∑ i : Fin n, x i * y i) ≠ 0) := by
  filter_upwards [eventually_ge_atTop 100, Formula.separation_of_rigidity c h] with n hn hsep
  intro s hs hsize ht
  apply hsep (bit_matrix_rigidity hn) s hsize
  rw [← Formula.truth_IP n]
  exact ht.computes hs

#check eventual_rectangle_lower_bound
#print axioms eventual_rectangle_lower_bound
#print axioms nonTreeWireMetric_every_field
#print axioms walsh_matrix_rigidity
#print axioms bit_matrix_rigidity
#print axioms inner_product_separation
#print axioms IP_not_in_PHcc
end RectangleRigidity
