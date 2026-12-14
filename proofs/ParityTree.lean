import ParityBlocks
import ParityConcentration
import ParityInterpolate

/-! Each node adds 81 children before taking one parity-preserving carry.
    Four rounds of ternary addition give the sum. Its subgaussian parameter
    grows by 9, then division by 3 leaves a growth factor of 3. -/
namespace RectangleRigidity.Parity
open Finset Real
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

def Can (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → Law Ω) (b : Ω → Bool) (m k : ℕ) (σ : ℝ) : Prop :=
  ∀ s : Finset ι, s.card ≤ m →
    ∃ A : (ι → Bool) → ℕ, Reads s A ∧ Budget k A ∧
      SubG (Law.independent p) (fun z => (A (b ∘ z):ℝ)) σ ∧
      ∀ x, (-1:F)^(A x) = ∏ i ∈ s, if x i then (-1:F) else 1

theorem leaf (p : ι → Law Ω) (b : Ω → Bool) : Can ι p b 1 1 (1/2) := by
  intro s hs
  by_cases h : s = ∅
  · subst s
    refine ⟨fun _ => 0,fun _ _ _ => rfl,fun j => small_const _ _,
      subG_bit (by simp),by simp⟩
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 from
    le_antisymm hs (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))
  refine ⟨fun x => if x i then 1 else 0,?_,?_,subG_bit (by intro x; dsimp only;split <;> decide),?_⟩
  · intro x y hxy
    dsimp only
    rw [hxy i (by simp)]
  · intro j
    match j with
    | 0 => exact (small_const 1 _).congr (by simp)
    | 1 => exact (small_var i).congr (by intro x; cases e : x i <;> simp [e,B])
    | j+2 =>
      apply (small_const 0 _).congr
      intro x
      unfold B
      rw [Nat.choose_eq_zero_of_lt (by dsimp only;split <;> omega),Nat.cast_zero]
  · intro x; cases e : x i <;> simp [e]

variable {p : ι → Law Ω} {b : Ω → Bool} {m k : ℕ} {σ : ℝ}
private theorem Can.join {n : ℕ} {τ υ : ℝ} (h : Can ι p b m k σ)
    (g : Can ι p b n k τ) (hsq : υ^2 = σ^2 + τ^2) : Can ι p b (m+n) (k+1) υ := by
  intro s hs
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (show min m s.card ≤ s.card from min_le_right _ _)
  obtain ⟨A,ha,ba,sa,pa⟩ := h u (hc.le.trans (min_le_left _ _))
  obtain ⟨D,hd,bd,sd,pd⟩ := g (s \ u) (by rw [card_sdiff_of_subset hu];omega)
  have hdis : Disjoint u (s \ u) := disjoint_sdiff_self_right
  refine ⟨fun x => A x + D x,?_,ba.add bd,add_subG b hsq hdis ha hd sa sd,?_⟩
  · intro x y hxy
    dsimp only
    rw [ha x y (fun i hi => hxy i (hu hi)),hd x y (fun i hi => hxy i (sdiff_subset hi))]
  · intro x
    rw [pow_add,pa,pd,← prod_union hdis,union_sdiff_of_subset hu]

private theorem Can.thrice (h : Can ι p b m k σ) : Can ι p b (m*3) (k+2) (√3*σ) := by
  have h₁ : Can ι p b m (k+1) σ := by
    intro s hs
    obtain ⟨A,ha,ba,sa,pa⟩ := h s hs
    exact ⟨A,ha,fun j => (ba j).mono (Nat.mul_le_mul_right _ (Nat.le_succ _)),sa,pa⟩
  have h₂ : Can ι p b (m+m) (k+1) (√2*σ) :=
    h.join h (by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)];ring)
  rw [show m*3=m+(m+m) by omega]
  exact h₁.join h₂ (by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),mul_pow,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring)

theorem Can.layer (h : Can ι p b m k σ) (hs : 1/2 ≤ σ) :
    Can ι p b (m*81) (3*(k+8)+2) (3*σ+2/3) := by
  have hd : Can ι p b (m*81) (k+8) (9*σ) := by
    have hw : √3*(√3*(√3*(√3*σ))) = 9*σ := by
      calc
        _ = ((√3)^2)^2*σ := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)];ring
    simpa only [mul_assoc,hw,show 3*(3*(3*3)) = (81:ℕ) by decide] using
      h.thrice.thrice.thrice.thrice
  rw [show 3*σ+2/3 = 9*σ/3+2/3 by ring]
  intro s hcard
  obtain ⟨A,ha,ba,sa,pa⟩ := hd s hcard
  refine ⟨fun x => carry (A x), fun x y hh => congrArg carry (ha x y hh),ba.compress,
    sa.round (by linarith) (fun _ => carry_dist _), fun x => (carry_sign _).trans (pa x)⟩

/-- At height h the cost of an interpolation term grows as 3^h.
    The centered subgaussian parameter is exactly the bound in Lemma 4.1. -/
theorem tree (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → Law Ω)
    (b : Ω → Bool) (h : ℕ) :
    ∃ (k : ℕ) (σ : ℝ), Can ι p b (81^h) k σ ∧ 1/2 ≤ σ ∧
      (k:ℝ)+13 = 14*(3:ℝ)^h ∧ σ = (5/6:ℝ)*3^h - 1/3 := by
  induction h with
  | zero => exact ⟨1,1/2,leaf p b,le_rfl,by norm_num,by norm_num⟩
  | succ h ih =>
    obtain ⟨k,σ,H,hσ,he,hg⟩ := ih
    rw [pow_succ,pow_succ]
    refine ⟨_,_,H.layer hσ,by linarith,?_,?_⟩
    · push_cast
      linarith
    · linarith

#print axioms tree
end RectangleRigidity.Parity
