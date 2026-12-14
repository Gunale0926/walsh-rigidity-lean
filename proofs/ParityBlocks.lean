import Curve

/-! Finite product distributions for the independent bits of Lemma 4.1. -/
namespace RectangleRigidity.Parity
open Finset Real
noncomputable section

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

def Law.independent (p : ι → Law Ω) : Law (ι → Ω) where
  mass z := ∏ i, (p i).mass (z i)
  nonneg _ := prod_nonneg (fun i _ => (p i).nonneg _)
  total := by rw [← Fintype.prod_sum];simp [Law.total]

def Law.mean (P : Law Ω) (X : Ω → ℝ) := ∑ z, P.mass z * X z

theorem Law.mean_add (P : Law Ω) (X Y : Ω → ℝ) :
    P.mean (fun z => X z + Y z) = P.mean X + P.mean Y := by
  simp [Law.mean,mul_add,sum_add_distrib]

/-- The centered exponential moment convention of the manuscript. -/
def SubG (P : Law Ω) (X : Ω → ℝ) (σ : ℝ) : Prop :=
  ∀ t : ℝ, (∑ z, P.mass z * exp (t * (X z - P.mean X))) ≤ exp ((t*σ)^2 / 2)

def Reads (S : Finset ι) (f : (ι → Bool) → ℕ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

private def mix (S : Finset ι) (u v : ι → Ω) := fun i => if i ∈ S then u i else v i

private def swap (S : Finset ι) : Equiv.Perm ((ι → Ω) × (ι → Ω)) :=
  let op := fun z : (ι → Ω) × (ι → Ω) => (mix S z.1 z.2, mix S z.2 z.1)
  have hh : Function.Involutive op := by
    intro z
    ext i <;> by_cases h : i ∈ S <;> simp [op,mix,h]
  ⟨op,op,hh,hh⟩

/-- Exchange coordinates between two independent samples. This preserves
    the product weights even when the one-bit distributions differ. -/
private theorem factor (p : ι → Law Ω) (S : Finset ι) (f g : (ι → Ω) → ℝ)
    (hf : ∀ u v, f (mix S u v) = f u) (hg : ∀ u v, g (mix S v u) = g u) :
    let P := Law.independent p
    (∑ u, P.mass u * (f u * g u)) =
      (∑ u, P.mass u * f u) * ∑ u, P.mass u * g u := by
  intro P
  have hp (u v : ι → Ω) : P.mass (mix S u v) * P.mass (mix S v u) = P.mass u * P.mass v := by
    simp only [P,Law.independent,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [mix,hi,mul_comm]
  have e := Equiv.sum_comp (swap (Ω:=Ω) S)
    (fun z => P.mass z.1 * P.mass z.2 * (f z.1 * g z.2))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  change (∑ u, ∑ v, P.mass (mix S u v) * P.mass (mix S v u) *
    (f (mix S u v) * g (mix S v u))) = _ at e
  simp only [hf,hg,hp] at e
  have h₁ (u v : ι → Ω) : P.mass u * P.mass v * (f u * g u) =
      P.mass u * (f u * g u) * P.mass v := by ring
  have h₂ (u v : ι → Ω) : P.mass u * P.mass v * (f u * g v) =
      P.mass u * f u * (P.mass v * g v) := by ring
  simpa only [h₁,h₂,← mul_sum,← sum_mul,P.total,mul_one] using e

theorem add_subG {S T : Finset ι} {f g : (ι → Bool) → ℕ} {σ τ υ : ℝ}
    {p : ι → Law Ω} (b : Ω → Bool) (hsq : υ^2 = σ^2 + τ^2)
    (hst : Disjoint S T) (hf : Reads S f) (hg : Reads T g)
    (h₁ : SubG (Law.independent p) (fun z => (f (b ∘ z):ℝ)) σ)
    (h₂ : SubG (Law.independent p) (fun z => (g (b ∘ z):ℝ)) τ) :
    SubG (Law.independent p) (fun z => ((f (b ∘ z) + g (b ∘ z) : ℕ):ℝ)) υ := by
  intro t
  let P := Law.independent p
  let X := fun z : ι → Ω => (f (b ∘ z):ℝ)
  let Y := fun z : ι → Ω => (g (b ∘ z):ℝ)
  let a := fun z => exp (t * (X z - P.mean X))
  let d := fun z => exp (t * (Y z - P.mean Y))
  have ha (u v : ι → Ω) : a (mix S u v) = a u := by
    unfold a X
    rw [hf (b ∘ mix S u v) (b ∘ u) (by intro i hi; simp [mix,hi])]
  have hd (u v : ι → Ω) : d (mix S v u) = d u := by
    unfold d Y
    have hh (i : ι) (hi : i ∈ T) : i ∉ S := fun hi' => disjoint_left.mp hst hi' hi
    rw [hg (b ∘ mix S v u) (b ∘ u) (by intro i hi; simp [mix,hh i hi])]
  have hscale : (t*υ)^2/2 = (t*σ)^2/2 + (t*τ)^2/2 := by rw [mul_pow,hsq];ring
  rw [hscale,Real.exp_add]
  have hpos : 0 ≤ ∑ z, P.mass z * d z :=
    sum_nonneg (fun z _ => mul_nonneg (P.nonneg _) (exp_pos _).le)
  refine le_trans (le_of_eq ?_) (mul_le_mul (h₁ t) (h₂ t) hpos (exp_pos _).le)
  rw [← factor p S a d ha hd]
  simp only [Nat.cast_add,Law.mean_add]
  refine sum_congr rfl fun z _ => ?_
  unfold a d P X Y
  rw [← Real.exp_add]
  congr 2
  ring

#print axioms add_subG
end
end RectangleRigidity.Parity
