import FormulaRank

/-!
A direct predicate model of the two-party communication hierarchy.
The classes of Razborov–Sherstov, Definition 7.3, use alternating fixed-depth
trees with a restricted leaf polarity. Here both polarities and arbitrary
AND/OR order are allowed. A depth bound permits shorter paths, and the fan-in
bound permits empty or unary lists. The direction needed for a lower bound
is from these trees to the exact-depth ternary model of FormulaRank.
-/

namespace RectangleRigidity.Formula

noncomputable section
open scoped Classical
open Filter

/-- Boolean predicates on a pair of inputs, with set-theoretic rectangle leaves.
    The depth and fan-in parameters are upper bounds. -/
inductive RectTree (α : Type) (s : ℕ) : ℕ → (α → α → Prop) → Prop
  | rect (h : ℕ) (A B : Set α) :
      RectTree α s h (fun x y => x ∈ A ∧ y ∈ B)
  | coRect (h : ℕ) (A B : Set α) :
      RectTree α s h (fun x y => ¬(x ∈ A ∧ y ∈ B))
  | any {h k : ℕ} (hk : k ≤ s) (g : Fin k → α → α → Prop)
      (children : ∀ i, RectTree α s h (g i)) :
      RectTree α s (h+1) (fun x y => ∃ i, g i x y)
  | all {h k : ℕ} (hk : k ≤ s) (g : Fin k → α → α → Prop)
      (children : ∀ i, RectTree α s h (g i)) :
      RectTree α s (h+1) (fun x y => ∀ i, g i x y)

/-- The constants bounding depth and the power of the binary logarithm are
    uniform across input lengths. The trees themselves need not be uniform. -/
def PHcc (f : (n : ℕ) → Bits n → Bits n → Prop) : Prop :=
  ∃ c h : ℕ, ∀ᶠ n : ℕ in atTop, ∃ s : ℕ,
    1 ≤ s ∧ s ≤ 2^((Nat.log 2 n)^c) ∧ RectTree (Bits n) s h (f n)

/-- Inner product modulo two, true at odd overlap. -/
def IP (n : ℕ) (x y : Bits n) : Prop := (∑ i, x i * y i) ≠ 0

variable {α : Type} {s k h : ℕ}

/-- Entrywise encoding of false and true as zero and one in F₃. -/
def truth (f : α → α → Prop) : Tab α :=
  Matrix.of fun x y => if f x y then 1 else 0

private theorem gate_any (g : Fin s → α → α → Prop) :
    truth (fun x y => ∃ i, g i x y) = gate false (fun i => truth (g i)) := by
  ext x y
  by_cases h : ∃ i, g i x y
  · obtain ⟨i, hi⟩ := h
    have h' : ¬∀ j, ¬g j x y := fun hn => hn i hi
    simp [gate, flip, allZero, h', show ∃ j, g j x y from ⟨i, hi⟩, truth]
  · push Not at h
    simp [gate, flip, allZero, truth, h]

private theorem gate_all (g : Fin s → α → α → Prop) :
    truth (fun x y => ∀ i, g i x y) = gate true (fun i => truth (g i)) := by
  ext x y
  by_cases h : ∀ i, g i x y
  · simp [gate, flip, allZero, truth, h]
  · simp [gate, flip, allZero, truth, sub_eq_zero, h]

private theorem lift_leaf (hs : 1 ≤ s) (P : α → α → Prop)
    (h0 : Computes α s 0 (truth P)) (h : ℕ) : Computes α s h (truth P) := by
  induction h with
  | zero => exact h0
  | succ h ih =>
    have he : truth P = gate true (fun _ : Fin s => truth P) := by
      rw [← gate_all (fun _ : Fin s => P)]
      have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
      simp
    rw [he]
    exact Computes.branch true _ (fun _ => ih)

private theorem rect_truth (hs : 1 ≤ s) (A B : Set α) (h : ℕ) :
    Computes α s h (truth (fun x y => x ∈ A ∧ y ∈ B)) := by
  apply lift_leaf hs
  convert Computes.leaf (ι := α) (s := s) (fun x => decide (x ∈ A))
    (fun y => decide (y ∈ B)) false using 1
  ext x y
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [truth, flip, hx, hy]

private theorem coRect_truth (hs : 1 ≤ s) (A B : Set α) (h : ℕ) :
    Computes α s h (truth (fun x y => ¬(x ∈ A ∧ y ∈ B))) := by
  apply lift_leaf hs
  convert Computes.leaf (ι := α) (s := s) (fun x => decide (x ∈ A))
    (fun y => decide (y ∈ B)) true using 1
  ext x y
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [truth, flip, hx, hy]

private theorem const_truth (hs : 1 ≤ s) (p : Prop) (h : ℕ) :
    Computes α s h (truth (fun _ _ => p)) := by
  convert rect_truth hs (fun _ : α => p) Set.univ h using 1
  simp
  rfl

private def fill (g : Fin k → α → α → Prop) (p : Prop) (i : Fin s) : α → α → Prop :=
  if hi : i.val < k then g ⟨i.val, hi⟩ else fun _ _ => p

private theorem fill_ok (hs : 1 ≤ s) (g : Fin k → α → α → Prop)
    (ih : ∀ i, Computes α s h (truth (g i))) (p : Prop) (i : Fin s) :
    Computes α s h (truth (fill g p i)) := by
  unfold fill
  split
  · apply ih
  · apply const_truth hs

theorem RectTree.computes {f : α → α → Prop} (hf : RectTree α s h f) (hs : 1 ≤ s) :
    Computes α s h (truth f) := by
  induction hf with
  | rect h A B => exact rect_truth hs A B h
  | coRect h A B => exact coRect_truth hs A B h
  | @any h k hk g _ ih =>
    have he : (fun x y => ∃ i, g i x y) = (fun x y => ∃ i : Fin s, fill g False i x y) := by
      funext x y
      apply propext
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i.castLE hk, by simpa [fill, i.isLt] using hi⟩
      · rintro ⟨i, hi⟩
        by_cases hi' : i.val < k
        · exact ⟨⟨_,hi'⟩, by simpa [fill, hi'] using hi⟩
        · simp [fill, hi'] at hi
    rw [he, gate_any]
    exact Computes.branch false _ (fill_ok hs g ih False)
  | @all h k hk g _ ih =>
    have he : (fun x y => ∀ i, g i x y) = (fun x y => ∀ i : Fin s, fill g True i x y) := by
      funext x y
      apply propext
      constructor
      · intro hall i
        by_cases hi' : i.val < k
        · simpa [fill, hi'] using hall ⟨_,hi'⟩
        · simp [fill, hi']
      · intro hall i
        simpa [fill, i.isLt] using hall (i.castLE hk)
    rw [he, gate_all]
    exact Computes.branch true _ (fill_ok hs g ih True)

theorem PHcc.inPH {f : (n : ℕ) → Bits n → Bits n → Prop} (hf : PHcc f) :
    InPH (fun n => truth (f n)) := by
  obtain ⟨c,h,he⟩ := hf
  refine ⟨c,h,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨s,hs,hsize,hf⟩ := hn
  exact ⟨s,hsize,hf.computes hs⟩

theorem truth_IP (n : ℕ) : truth (IP n) = bitIP n F := by
  ext x y
  by_cases h : (∑ i, x i * y i) = 0 <;> simp [IP, truth, bitIP, h]

theorem IP_of_not_InPH (h : ¬InPH (fun n => bitIP n F)) : ¬ PHcc IP := by
  intro hf
  apply h
  simp_rw [← truth_IP]
  exact hf.inPH

#print axioms IP_of_not_InPH

end
end RectangleRigidity.Formula
