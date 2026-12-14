import MatrixRigidity
import OAI.LinearAlgebra.FiniteFourier.Transform

/-! Enumerate all characters of the binary cube in the original field F₃. -/
open OAI.LinearAlgebra.FiniteFourier
namespace RectangleRigidity

noncomputable section

private def sign3 (z : ZMod 2) : (ZMod 3)ˣ :=
  if z = 0 then 1 else -1

private theorem sign3_add : ∀ a b : ZMod 2, sign3 (a+b) = sign3 a * sign3 b := by
  decide

private theorem sign3_inj : Function.Injective sign3 := by
  intro a b
  exact (show ∀ x y : ZMod 2, sign3 x = sign3 y → x = y by decide) a b

def walshChar {n : ℕ} (x : Bits n) : Character (Bits n) (ZMod 3) where
  toFun y := sign3 (∑ i, x i * y.toAdd i)
  map_one' := by simp [sign3]
  map_mul' := by
    intro u v
    simp [mul_add, Finset.sum_add_distrib, sign3_add]

private theorem walshChar_inj (n : ℕ) : Function.Injective (@walshChar n) := by
  intro x y h
  funext i
  have he := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)))
  change sign3 (∑ j, x j * (Pi.single i (1 : ZMod 2) : Bits n) j) =
    sign3 (∑ j, y j * (Pi.single i (1 : ZMod 2) : Bits n) j) at he
  apply sign3_inj
  simpa [Pi.single_apply] using he

theorem cube_admissible {n : ℕ} (hn : 0 < n) : Admissible (Bits n) (ZMod 3) := by
  constructor
  · have h2 : (2 : ZMod 3) ≠ 0 := by decide
    rw [show Fintype.card (Bits n) = 2 ^ n by simp [Bits, ZMod.card],
        Nat.cast_pow, Nat.cast_ofNat]
    exact pow_ne_zero n h2
  · have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have h2 : AddMonoid.exponent (Bits n) = 2 := by
      refine (AddMonoid.exponent_eq_prime_iff Nat.prime_two).2 ?_
      intro g hg
      have hg2 : (2:ℕ) • g = 0 := by
        funext i
        change (2:ℕ) • (g i) = (0 : ZMod 2)
        exact (show ∀ z : ZMod 2, (2:ℕ) • z = 0 by decide) (g i)
      exact ((Nat.prime_two.dvd_iff_eq (mt AddMonoid.addOrderOf_eq_one_iff.mp hg)).mp
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hg2)).symm
    rw [h2]
    exact ⟨-1, IsPrimitiveRoot.neg_one 3 (by decide)⟩

def walshEquiv {n : ℕ} (hn : 0 < n) : Bits n ≃ Character (Bits n) (ZMod 3) :=
  Equiv.ofBijective walshChar ((Fintype.bijective_iff_injective_and_card _).2
    ⟨walshChar_inj n, (card_character _ _ (cube_admissible hn)).symm⟩)

theorem character_table_eq_walsh {n : ℕ} (hn : 0 < n) :
    (fourierMatrix (Bits n) (ZMod 3)).submatrix (walshEquiv hn) id = walsh n (ZMod 3) := by
  ext x y
  change (sign3 (∑ i, x i * y i) : ZMod 3) = (if (∑ i, x i * y i) = 0 then 1 else -1)
  unfold sign3
  split <;> simp

end
#print axioms character_table_eq_walsh
end RectangleRigidity
