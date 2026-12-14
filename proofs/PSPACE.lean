import Hierarchy

/-! Polylogarithmic-depth rectangle trees. Inner product uses binary fan-in
    and two levels per subdivision of the coordinates. -/

namespace RectangleRigidity.Formula

open Filter

/-- Both the depth and the logarithm of the fan-in are polylogarithmic. -/
def PSPACEcc (f : (n : ℕ) → Bits n → Bits n → Prop) : Prop :=
  ∃ c k : ℕ, ∀ᶠ n : ℕ in atTop, ∃ s h : ℕ,
    1 ≤ s ∧ s ≤ 2^((Nat.log 2 n)^c) ∧ h ≤ (Nat.log 2 n)^k ∧
    RectTree (Bits n) s h (f n)

theorem PHcc_subset_PSPACEcc : ∀ f, PHcc f → PSPACEcc f := by
  rintro f ⟨c,h,he⟩
  refine ⟨c,1,?_⟩
  filter_upwards [he, eventually_ge_atTop (2^h : ℕ)] with n hn hn'
  obtain ⟨s,hs,hsize,hf⟩ := hn
  exact ⟨s,h,hs,hsize,by simpa using Nat.le_log_of_pow_le (by decide : 1 < 2) hn',hf⟩

private theorem binary_and {α : Type} {h : ℕ} {P Q : α → α → Prop}
    (hp : RectTree α 2 h P) (hq : RectTree α 2 h Q) :
    RectTree α 2 (h+1) (fun x y => P x y ∧ Q x y) := by
  let g := fun i : Fin 2 => if i = 0 then P else Q
  have hg : ∀ i, RectTree α 2 h (g i) := by
    intro i
    unfold g
    split <;> assumption
  simpa [Fin.forall_fin_two, g] using RectTree.all (le_refl 2) g hg

/-- A binary tree for either parity of a sum on at most 2^d coordinates. -/
theorem parity_tree {n : ℕ} (d : ℕ) (S : Finset (Fin n)) (hS : S.card ≤ 2^d)
    (b : ZMod 2) :
    RectTree (Bits n) 2 (2*d) (fun x y => (∑ i ∈ S, x i * y i) = b) := by
  induction d generalizing S b with
  | zero =>
    rw [pow_zero] at hS
    by_cases he : S.card = 0
    · rw [Finset.card_eq_zero.mp he]
      simpa using! RectTree.rect (α := Bits n) (s := 2) 0 (fun _ => (0 : ZMod 2) = b) Set.univ
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    let A : Set (Bits n) := {x | x i = 1}
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) b with rfl | rfl
    · convert RectTree.coRect (α := Bits n) (s := 2) 0 A A using 1
      funext x y
      simp only [Finset.sum_singleton]
      exact propext ((show ∀ a b : ZMod 2, a*b = 0 ↔ ¬(a = 1 ∧ b = 1) by decide) _ _)
    · convert RectTree.rect (α := Bits n) (s := 2) 0 A A using 1
      funext x y
      simp only [Finset.sum_singleton]
      exact propext ((show ∀ a b : ZMod 2, a*b = 1 ↔ a = 1 ∧ b = 1 by decide) _ _)
  | succ d ih =>
    rw [pow_succ] at hS
    obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq (min_le_right (2^d) S.card)
    have hleft : (S \ T).card ≤ 2^d := by
      rw [Finset.card_sdiff_of_subset hT, hcard]
      omega
    have hright : T.card ≤ 2^d := hcard.le.trans (min_le_left _ _)
    -- Guess the parity of the first part, then check both parts in parallel.
    let g := fun (a : ZMod 2) (x y : Bits n) =>
      (∑ i ∈ S \ T, x i * y i) = a ∧ (∑ i ∈ T, x i * y i) = b - a
    have hg : ∀ a : ZMod 2, RectTree (Bits n) 2 (2*d+1) (g a) :=
      fun a => binary_and (ih _ hleft a) (ih _ hright (b-a))
    rw [Nat.mul_succ]
    convert RectTree.any (le_refl 2) g hg using 1
    funext x y
    rw [← Finset.sum_sdiff hT]
    exact propext ((show ∀ u v b : ZMod 2,
      u + v = b ↔ ∃ a : ZMod 2, u = a ∧ v = b - a by decide) _ _ _)

theorem IP_in_PSPACEcc : PSPACEcc IP := by
  refine ⟨1,2,?_⟩
  filter_upwards [eventually_ge_atTop (2^3 : ℕ)] with n hn
  have hl : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  refine ⟨2, 2*(Nat.log 2 n + 1), by decide, ?_, ?_, ?_⟩
  · rw [pow_one]
    exact Nat.le_self_pow (by omega) 2
  · nlinarith
  · have hc : (Finset.univ : Finset (Fin n)).card ≤ 2^(Nat.log 2 n + 1) := by
      simpa using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    convert parity_tree _ _ hc 1 using 1
    funext x y
    exact propext ((show ∀ z : ZMod 2, z ≠ 0 ↔ z = 1 by decide) _)

#print axioms PHcc_subset_PSPACEcc
#print axioms IP_in_PSPACEcc
end RectangleRigidity.Formula
