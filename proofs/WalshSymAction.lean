import HalfUpper
import PauliAverage

/-! The projective shift and sign action on the binary cube. -/
namespace RectangleRigidity.WalshSym
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {n : ℕ}

theorem double (x : Bits n) : x + x = 0 := by
  funext i
  exact (show ∀ a : ZMod 2, a+a = 0 by decide) (x i)

theorem shift_cancel (x a : Bits n) : x + a + a = x := by
  rw [add_assoc, double, add_zero]

theorem shift_eq (x a y : Bits n) : x+a = y ↔ x = y+a := by
  constructor
  · rintro rfl
    exact (shift_cancel _ _).symm
  · rintro rfl
    exact shift_cancel _ _

theorem symm (K : Type) [Field K] (x y : Bits n) :
    walsh n K x y = walsh n K y x := by
  simp [walsh, mul_comm]

theorem zero (K : Type) [Field K] (x : Bits n) : walsh n K x 0 = 1 := by
  simp [walsh]

theorem sign_ne (K : Type) [Field K] (x y : Bits n) : walsh n K x y ≠ 0 := by
  unfold walsh
  rw [Matrix.of_apply]
  split <;> simp

theorem add_left (K : Type) [Field K] (x y z : Bits n) :
    walsh n K (x+y) z = walsh n K x z * walsh n K y z := by
  have h (a b : ZMod 2) : (if a+b = 0 then (1:K) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    have hh : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hh a with rfl|rfl <;> rcases hh b with rfl|rfl <;>
      simp [show (1 : ZMod 2) + 1 = 0 by decide]
  simp only [walsh, Matrix.of_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact h _ _

theorem add_right (K : Type) [Field K] (x y z : Bits n) :
    walsh n K x (y+z) = walsh n K x y * walsh n K x z := by
  rw [symm, add_left, symm K y, symm K z]

theorem sign_square (K : Type) [Field K] (x y : Bits n) :
    walsh n K x y * walsh n K x y = 1 := by
  rw [← add_right, double, zero]

/-- Translate by the first coordinate and modulate by the second. -/
def shiftSign (K : Type) [Field K] (p : Bits n × Bits n) :
    (Bits n → K) ≃ₗ[K] (Bits n → K) where
  toFun f x := walsh n K x p.2 * f (x + p.1)
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]
  invFun f x := walsh n K (x+p.1) p.2 * f (x+p.1)
  left_inv f := by
    funext x
    simp only [shift_cancel, ← mul_assoc, sign_square, one_mul]
  right_inv f := by
    funext x
    simp only [shift_cancel, ← mul_assoc, sign_square, one_mul]

theorem shiftSign_apply (p : Bits n × Bits n) (f : Bits n → K) (x : Bits n) :
    shiftSign K p f x = walsh n K x p.2 * f (x+p.1) := rfl

theorem shiftSign_single (K : Type) [Field K] (p : Bits n × Bits n) (j : Bits n) :
    shiftSign K p (Pi.single j 1) =
      walsh n K (j+p.1) p.2 • Pi.single (j+p.1) 1 := by
  funext i
  simp only [shiftSign_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, shift_eq i p.1 j]
  split <;> simp_all

/-- Products agree with the indexed sum up to a nonzero scalar. -/
theorem permutes (U : Submodule K (Bits n → K)) :
    PauliAverage.Permutes (shiftSign K) U := by
  intro p
  refine ⟨Equiv.addLeft p, fun q => ?_⟩
  have he : (shiftSign K p).toLinearMap.comp (shiftSign K q).toLinearMap =
      walsh n K p.1 q.2 • (shiftSign K (p+q)).toLinearMap := by
    apply LinearMap.ext
    intro f
    funext x
    change shiftSign K p (shiftSign K q f) x = walsh n K p.1 q.2 * shiftSign K (p+q) f x
    rw [shiftSign_apply, shiftSign_apply, shiftSign_apply, Prod.fst_add, Prod.snd_add,
      add_left, add_right, add_assoc]
    ring
  rw [← Submodule.map_comp, he, Submodule.map_smul _ _ _ (sign_ne K _ _)]
  rfl

/-- Averaging over the signs extracts one coordinate of a vector. -/
private theorem project (f : Bits n → K) (j : Bits n) :
    (∑ b, walsh n K j b • shiftSign K ((0:Bits n),b) f) = (2:K)^n • Pi.single j (f j) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shiftSign_apply, add_zero,
    ← mul_assoc, ← Finset.sum_mul]
  have h : (∑ b, walsh n K j b * walsh n K i b) =
      (walsh n K * walsh n K) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun b _ => by rw [symm K i b])
  rw [h, walsh_square, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply]
  by_cases hi : i = j
  · subst i; simp
  · simp [hi, Ne.symm hi]

theorem irreducible (hK : ringChar K ≠ 2) (n : ℕ) :
    PauliAverage.Irreducible (shiftSign K (n := n)) := by
  intro U hU
  by_cases hu : U = ⊥
  · exact Or.inl hu
  right
  have stable (p : Bits n × Bits n) {v : Bits n → K} (hv : v ∈ U) : shiftSign K p v ∈ U := by
    rw [← hU p]
    exact ⟨v, hv, rfl⟩
  obtain ⟨f,hf,hne⟩ := U.ne_bot_iff.mp hu
  obtain ⟨j,hj⟩ : ∃ j, f j ≠ 0 := Function.ne_iff.mp hne
  have hone : Pi.single j (1 : K) ∈ U := by
    apply (U.smul_mem_iff hj).mp
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
    apply (U.smul_mem_iff (pow_ne_zero n (Ring.two_ne_zero hK))).mp
    rw [← project f j]
    exact U.sum_mem (fun b _ => U.smul_mem _ (stable _ hf))
  have hsingle (i : Bits n) : Pi.single i (1 : K) ∈ U := by
    have he : shiftSign K (j+i,0) (Pi.single j 1) = Pi.single i 1 := by
      simp only [shiftSign_single, zero, one_smul, ← add_assoc, double, zero_add]
    rw [← he]
    exact stable _ hone
  apply Submodule.eq_top_iff'.mpr
  intro v
  have he : (∑ i, v i • Pi.single i (1 : K)) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← he]
  exact U.sum_mem (fun i _ => U.smul_mem _ (hsingle i))

#print axioms permutes
#print axioms irreducible
end
end RectangleRigidity.WalshSym
