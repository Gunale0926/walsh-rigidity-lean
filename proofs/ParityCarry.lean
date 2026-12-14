import ParityCost

/-! Carry propagation in the binomial basis. -/
namespace RectangleRigidity.Parity
open Finset

def carry (u : ℕ) : ℕ := u/3 + if u%3 = 1 then 1 else 0
def B (u j : ℕ) : F := (u.choose j : F)

theorem carry_sign (u : ℕ) : (-1 : F)^(carry u) = (-1:F)^u := by
  have hm : carry u % 2 = u % 2 := by unfold carry; split <;> omega
  have he (v : ℕ) : (-1 : F)^v = (-1 : F)^(v%2) := by
    conv_lhs => rw [← Nat.mod_add_div v 2, pow_add, pow_mul]
    simp
  rw [he (carry u),hm,← he u]

theorem carry_dist (u : ℕ) : |(carry u : ℝ) - (u:ℝ)/3| ≤ 2/3 := by
  have h : 3*carry u ≤ u+2 ∧ u ≤ 3*carry u+2 := by unfold carry; split <;> omega
  have hh : 3*(carry u:ℝ) ≤ (u:ℝ)+2 ∧ (u:ℝ) ≤ 3*(carry u:ℝ)+2 := by exact_mod_cast h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem lucas (u j r : ℕ) (hr : r < 3) :
    B u (3*j+r) = B (u%3) r * B (u/3) j := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ 3).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=u) (k:=3*j+r) (p:=3))
  rw [show (3*j+r)%3 = r by omega, show (3*j+r)/3 = j by omega,Nat.cast_mul] at h
  exact h

@[simp] theorem B_zero (u : ℕ) : B u 0 = 1 := by simp [B]

theorem B_step (u j : ℕ) : B (u+1) (j+1) = B u j + B u (j+1) := by
  simp [B,Nat.choose_succ_succ]

theorem B_carry (u j : ℕ) :
    B (carry u) (j+1) = B u (3*(j+1)) + B u (3*j+1) + B u (3*j+2) := by
  have h := lucas u (j+1) 0 (by decide)
  rw [add_zero,B_zero,one_mul] at h
  rw [h,lucas u j 1 (by decide),lucas u j 2 (by decide)]
  have hu := Nat.mod_lt u (by decide : 0 < 3)
  unfold carry
  generalize u % 3 = a at *
  have e : B a 1 + B a 2 = if a = 1 then 1 else 0 := by
    interval_cases a <;> decide
  rw [add_assoc, ← add_mul,e]
  split
  · rw [B_step,one_mul,add_comm]
  · simp

variable {ι : Type} [DecidableEq ι]
def Budget (k : ℕ) (A : (ι → Bool) → ℕ) : Prop :=
  ∀ j, Small (k*j) (fun x => B (A x) j)

variable {k : ℕ} {A D : (ι → Bool) → ℕ}
theorem Budget.add (ha : Budget k A) (hd : Budget k D) :
    Budget (k+1) (fun x => A x + D x) := by
  intro j
  rw [add_mul,one_mul]
  let u (z : ℕ × ℕ) (x : ι → Bool) := B (A x) z.1 * B (D x) z.2
  have h := small_sum (antidiagonal j) u (k:=k*j) (l:=j)
    (by rw [Finset.Nat.card_antidiagonal];exact Nat.lt_two_pow_self)
    (by
      intro z hz
      have e : z.1 + z.2 = j := mem_antidiagonal.mp hz
      exact ((ha z.1).mul (hd z.2)).mono (by rw [← mul_add,e]))
  exact h.congr fun x => by simp [u,B,Nat.add_choose_eq]

theorem Budget.compress (ha : Budget k A) :
    Budget (3*k+2) (fun x => carry (A x)) := by
  intro j
  cases j with
  | zero => simpa only [B_zero] using (small_const (ι:=ι) 1 ((3*k+2)*0))
  | succ j =>
    have h := (ha (3*(j+1))).add ((ha (3*j+1)).mono (Nat.mul_le_mul_left _ (by omega)))
    have h' := h.add ((ha (3*j+2)).mono (by
      exact le_trans (Nat.mul_le_mul_left k (show 3*j+2 ≤ 3*(j+1) by omega)) (Nat.le_succ _)))
    apply Small.mono (h'.congr fun x => (B_carry (A x) j).symm)
    nlinarith

#print axioms B_carry
#print axioms Budget.compress
end RectangleRigidity.Parity
