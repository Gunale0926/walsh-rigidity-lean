import ParityCarry

/-! Discrete antiderivatives in the binomial basis give interpolation on
    consecutive integers even if the interval is longer than the characteristic. -/
namespace RectangleRigidity.Parity
open Finset

theorem interpolate (a l : ℕ) (f : ℕ → F) :
    ∃ c : ℕ → F, ∀ u, a ≤ u → u ≤ a+l →
      (∑ j ∈ range (l+1), c j * B u j) = f u := by
  induction l generalizing f with
  | zero =>
    refine ⟨fun _ => f a, ?_⟩
    intro u ha hb
    obtain rfl : u = a := by omega
    simp
  | succ l ih =>
    obtain ⟨c,hc⟩ := ih (fun u => f (u+1) - f u)
    let G (u : ℕ) := ∑ j ∈ range (l+1), c j * B u (j+1)
    have step (u : ℕ) (h : a ≤ u) (h' : u ≤ a+l) :
        G (u+1) = f (u+1) - f u + G u := by
      unfold G
      simp_rw [B_step,mul_add,sum_add_distrib,hc u h h']
    let b := f a - G a
    refine ⟨fun j => Nat.casesOn j b c, ?_⟩
    intro u hu hv
    rw [sum_range_succ',B_zero,mul_one]
    change G u + b = f u
    induction u, hu using Nat.le_induction with
    | base => unfold b; abel
    | succ u h ih' =>
      rw [step u h (by omega),add_assoc,ih' (by omega)]
      abel

variable {ι : Type} [DecidableEq ι]
theorem Budget.interpolate_sign {A : (ι → Bool) → ℕ} {k : ℕ} (h : Budget k A)
    (a l : ℕ) :
    ∃ f : Fn ι, Small ((k+1)*l) f ∧
      ∀ x, a ≤ A x → A x ≤ a+l → f x = (-1:F)^(A x) := by
  obtain ⟨c,hc⟩ := interpolate a l (fun n => (-1 : F)^n)
  refine ⟨fun x => ∑ j ∈ range (l+1), c j * B (A x) j,?_,fun x => hc (A x)⟩
  rw [add_mul,one_mul]
  apply small_sum (u:=fun j x => c j * B (A x) j)
  · rw [card_range]
    exact Nat.lt_two_pow_self
  · intro j hj
    exact ((small_const (c j) 0).mul (h j)).mono
      (by rw [zero_add]; exact Nat.mul_le_mul_left k (Nat.le_of_lt_succ (mem_range.mp hj)))

#print axioms Budget.interpolate_sign
end RectangleRigidity.Parity
