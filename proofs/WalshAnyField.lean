import Variable

/-! The Walsh tradeoff and its fixed-error specialization over
    every field of characteristic different from two. -/
open OAI.LinearAlgebra.FiniteFourier
namespace RectangleRigidity.WalshAnyField
noncomputable section
variable {K : Type} [Field K]

private def signK (K : Type) [Field K] (z : ZMod 2) : Kˣ :=
  if z = 0 then 1 else -1

private theorem signK_add (K : Type) [Field K] (a b : ZMod 2) :
    signK K (a+b) = signK K a * signK K b := by
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) a with rfl | rfl <;>
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) b with rfl | rfl <;>
      simp [signK, show (1:ZMod 2) + 1 = 0 by decide]

private theorem signK_inj (hK : ringChar K ≠ 2) : Function.Injective (signK K) := by
  intro a b h
  have he := congrArg (fun z : Kˣ => (z : K)) h
  have hn := Ring.neg_one_ne_one_of_char_ne_two hK
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) a with rfl | rfl <;>
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) b with rfl | rfl <;>
      simp [signK, hn, Ne.symm hn] at he ⊢

def walshChar (K : Type) [Field K] {n : ℕ} (x : Bits n) : Character (Bits n) K where
  toFun y := signK K (∑ i, x i * y.toAdd i)
  map_one' := by simp [signK]
  map_mul' := by
    intro u v
    simp [mul_add, Finset.sum_add_distrib, signK_add]

private theorem walshChar_inj (hK : ringChar K ≠ 2) (n : ℕ) : Function.Injective (@walshChar K _ n) := by
  intro x y h
  funext i
  have he := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)))
  change signK K (∑ j, x j * (Pi.single i (1 : ZMod 2) : Bits n) j) =
    signK K (∑ j, y j * (Pi.single i (1 : ZMod 2) : Bits n) j) at he
  apply signK_inj hK
  simpa [Pi.single_apply] using he

theorem cube_admissible {n : ℕ} (hK : ringChar K ≠ 2) (hn : 0 < n) : Admissible (Bits n) K := by
  constructor
  · have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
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
    exact ⟨-1, IsPrimitiveRoot.neg_one (ringChar K) hK⟩

def walshEquiv {n : ℕ} (hK : ringChar K ≠ 2) (hn : 0 < n) : Bits n ≃ Character (Bits n) K :=
  Equiv.ofBijective (walshChar K) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨walshChar_inj hK n, (card_character _ _ (cube_admissible hK hn)).symm⟩)

theorem character_table_eq_walsh {n : ℕ} (hK : ringChar K ≠ 2) (hn : 0 < n) :
    (fourierMatrix (Bits n) K).submatrix (walshEquiv hK hn) id = walsh n K := by
  ext x y
  change (signK K (∑ i, x i * y i) : K) = (if (∑ i, x i * y i) = 0 then 1 else -1)
  unfold signK
  split <;> simp


private theorem cube_log (n : ℕ) :
    Real.logb 2 (Fintype.card (Bits n) : ℝ) = n := by
  rw [show Fintype.card (Bits n) = 2 ^ n by simp [Bits, ZMod.card],
    Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one]

theorem walsh_tradeoff {n : ℕ} (hK : ringChar K ≠ 2) {a : ℝ}
    (ha : 1 ≤ a) (ha' : 10*a ≤ Real.sqrt n)
    (A : Matrix (Bits n) (Bits n) K)
    (hrank : (A.rank : ℝ) ≤ (2:ℝ) ^ (a * Real.sqrt n)) :
    (2:ℝ) ^ (2*(n:ℝ) - 9*a^2) < (edits (walsh n K) A : ℝ) := by
  have hp : 0 < n := by
    by_contra! hz
    have hn : n = 0 := by omega
    simp [hn] at ha'
    linarith
  have h := abelian_tradeoff (cube_admissible hK hp) (walshEquiv hK hp) (cube_log n) ha ha' A hrank
  rw [character_table_eq_walsh] at h
  exact h

theorem walsh_high_tradeoff {n : ℕ} (hK : ringChar K ≠ 2) {a : ℝ}
    (ha : 1 ≤ a) (ha' : 10*a ≤ Real.sqrt n)
    (A : Matrix (Bits n) (Bits n) K)
    (hrank : (A.rank : ℝ) ≤ (2:ℝ) ^ ((n:ℝ) - 9*a^2)) :
    (2:ℝ) ^ ((n:ℝ) + a * Real.sqrt n) < (edits (walsh n K) A : ℝ) := by
  have hp : 0 < n := by
    by_contra! hz
    have hn : n = 0 := by omega
    simp [hn] at ha'
    linarith
  have h := abelian_high_tradeoff (cube_admissible hK hp) (walshEquiv hK hp) (cube_log n) ha ha' A hrank
  rw [character_table_eq_walsh] at h
  exact h

/-- Both directions of the finite inequality in Theorem 1.2. -/
theorem walsh_curve {n : ℕ} (hK : ringChar K ≠ 2) (hn : 1 ≤ n)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (A : Matrix (Bits n) (Bits n) K)
    (hrank : (A.rank : ℝ) ≤ (2:ℝ)^((n:ℝ)*p))
    (hedits : (edits (walsh n K) A : ℝ) ≤ (2:ℝ)^((n:ℝ)*(1+q))) :
    Real.sqrt (1-p^2) - Real.sqrt (8*Real.sqrt 2/n) ≤ q ∧
    Real.sqrt (1-q^2) - Real.sqrt (8*Real.sqrt 2/n) ≤ p := by
  apply abelian_curve (cube_admissible hK hn) (walshEquiv hK hn)
    (cube_log n) (by positivity) hp hq A hrank
  rwa [character_table_eq_walsh]

/-- Theorem 1.1 with no rounding convention needed for the real rank budget. -/
theorem walsh_all_fields {n : ℕ} (hK : ringChar K ≠ 2) (hn : 100 ≤ n)
    (A : Matrix (Bits n) (Bits n) K)
    (hrank : (A.rank : ℝ) ≤ (2:ℝ) ^ (Real.sqrt n)) :
    4^n < 512 * edits (walsh n K) A := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have ht := Real.sqrt_le_sqrt hn'
  norm_num at ht
  have h := walsh_tradeoff hK (a := 1) le_rfl (by simpa using ht) A (by simpa using hrank)
  apply edits_of_nine
  simpa using h

#print axioms walsh_tradeoff
#print axioms walsh_high_tradeoff
#print axioms walsh_curve
#print axioms walsh_all_fields
end
end RectangleRigidity.WalshAnyField
