import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde

/-! Sparsity and degree budgets for functions on the Boolean cube over F₃. -/
namespace RectangleRigidity.Parity
open Finset
variable {ι : Type}
abbrev F := ZMod 3
abbrev Fn (ι : Type) := (ι → Bool) → F

def mon (S : Finset ι) (x : ι → Bool) : F :=
  ∏ i ∈ S, if x i then 1 else 0

def Small (k : ℕ) (f : Fn ι) : Prop :=
  ∃ (s : Finset (Finset ι)) (c : Finset ι → F),
    s.card ≤ 2^k ∧ (∀ S ∈ s, S.card ≤ k) ∧ ∀ x, f x = ∑ S ∈ s, c S * mon S x

variable {k l : ℕ} {f g : Fn ι}
theorem Small.mono (h : Small k f) (hk : k ≤ l) : Small l f := by
  obtain ⟨s,c,hs,hd,he⟩ := h
  exact ⟨s,c,hs.trans (Nat.pow_le_pow_right (by decide) hk),
    fun S hS => (hd S hS).trans hk,he⟩

theorem Small.congr (h : Small k f) (he : ∀ x, f x = g x) : Small k g :=
  funext he ▸ h

theorem small_const (c : F) (k : ℕ) : Small k (fun _ : ι → Bool => c) := by
  refine ⟨{∅}, fun _ => c, ?_, ?_, ?_⟩
  · simpa using Nat.one_le_pow k 2 (by decide)
  · simp
  · simp [mon]

theorem small_var (i : ι) : Small 1 (fun x => if x i then 1 else 0) := by
  refine ⟨{{i}}, fun _ => 1, ?_, ?_, ?_⟩ <;> simp [mon]

variable [DecidableEq ι]

theorem collect {α : Type} (t : Finset α) (u : α → Finset ι) (c : α → F)
    (hc : t.card ≤ 2^k) (hd : ∀ i ∈ t, (u i).card ≤ k)
    (he : ∀ x, f x = ∑ i ∈ t, c i * mon (u i) x) : Small k f := by
  refine ⟨t.image u,fun S => ∑ i ∈ t with u i = S, c i, card_image_le.trans hc,?_,?_⟩
  · intro S hS
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
    exact hd i hi
  · intro x
    rw [he, ← sum_fiberwise_of_maps_to (g := u)
      (fun i hi => mem_image_of_mem u (show i ∈ t from hi)) (fun i => c i * mon (u i) x)]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_mul]
    exact sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])

theorem Small.mul (a : Small k f) (b : Small l g) :
    Small (k+l) (fun x => f x * g x) := by
  obtain ⟨s,c,hs,hd,he⟩ := a
  obtain ⟨t,d,ht,hj,hf⟩ := b
  apply collect (s ×ˢ t) (fun z => z.1 ∪ z.2) (fun z => c z.1 * d z.2)
  · rw [card_product,pow_add]
    exact Nat.mul_le_mul hs ht
  · intro z hz
    obtain ⟨a,b⟩ := mem_product.mp hz
    exact (card_union_le _ _).trans (Nat.add_le_add (hd _ a) (hj _ b))
  · intro x
    rw [he,hf,sum_mul_sum,sum_product]
    refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
    have h : mon (S ∪ T) x = mon S x * mon T x := by
      simp only [mon,prod_ite_zero,prod_const_one,forall_mem_union]
      split_ifs <;> simp_all only [mul_one,mul_zero] <;> tauto
    rw [h]
    ring

theorem small_sum {α : Type} (t : Finset α) (u : α → Fn ι)
    (ht : t.card ≤ 2^l) (hs : ∀ i ∈ t, Small k (u i)) :
    Small (k+l) (fun x => ∑ i ∈ t, u i x) := by
  classical
  have h : ∀ i, Small k (if i ∈ t then u i else fun _ => 0) := by
    intro i
    split
    · exact hs i ‹_›
    · exact small_const 0 k
  unfold Small at h
  choose s c hcard hdeg he using h
  apply collect (t.sigma s) (fun z => z.2) (fun z => c z.1 z.2)
  · rw [card_sigma,add_comm,pow_add]
    calc
      _ ≤ ∑ _i ∈ t, 2^k := sum_le_sum fun i _ => hcard i
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (2^k) ht
  · intro z hz
    exact (hdeg z.1 _ (mem_sigma.mp hz).2).trans (Nat.le_add_right _ _)
  · intro x
    rw [← sum_sigma' t s (fun i S => c i S * mon S x)]
    exact sum_congr rfl fun i hi => by simpa [hi] using he i x

theorem Small.add (a : Small k f) (b : Small k g) :
    Small (k+1) (fun x => f x + g x) := by
  have h := small_sum (univ : Finset Bool) (fun i => if i then g else f)
    (l := 1) (k := k) (by simp) (fun i _ => by cases i <;> simp [a,b])
  exact h.congr (by simp [add_comm])

#print axioms Small.mul
#print axioms small_sum
end RectangleRigidity.Parity
