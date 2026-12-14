import ParityTree
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Sparse parity under arbitrary finite product distributions.
    A bit may be an arbitrary function of one sample, e.g. the product of two bits. -/
namespace RectangleRigidity.Parity
open Finset Real

private theorem height {m : ℕ} (hm : 0 < m) :
    ∃ h : ℕ, m ≤ 81^h ∧ (9:ℝ)^h ≤ 9*√(m:ℝ) := by
  have h : ∃ l : ℕ, m ≤ 81^l :=
    ⟨m,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) m)⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases e : Nat.find h with
  | zero =>
    have h1 : (1:ℝ) ≤ √(m:ℝ) := by
      exact Real.one_le_sqrt.mpr (by exact_mod_cast hm)
    rw [pow_zero]
    linarith
  | succ l =>
    have he : 81^l < m := lt_of_not_ge (Nat.find_min h (show l < Nat.find h by omega))
    have h' : (9:ℝ)^l ≤ √(m:ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul,mul_comm, pow_mul,show (9:ℝ)^2=81 by norm_num]
      exact_mod_cast he.le
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left h' (by norm_num)

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

theorem approx_product (p : ι → Law Ω) (b : Ω → Bool) (hn : 0 < Fintype.card ι) {d : ℝ} (hd : 1 ≤ d) :
    ∃ (s : Finset (Finset ι)) (c : Finset ι → ZMod 3),
      (s.card : ℝ) ≤ (2:ℝ) ^ (4096 * Real.sqrt ((Fintype.card ι:ℝ) * d)) ∧
      (∀ S ∈ s, (S.card : ℝ) ≤ 4096 * Real.sqrt ((Fintype.card ι:ℝ) * d)) ∧
      (∑ z : ι → Ω with
        (∑ S ∈ s, c S * ∏ i ∈ S, if b (z i) then (1 : ZMod 3) else 0) ≠
        (∏ i, if b (z i) then (-1 : ZMod 3) else 1),
          (Law.independent p).mass z) ≤ (2:ℝ)^(-d) := by
  obtain ⟨h,h₁,h₂⟩ := height hn
  obtain ⟨k,σ,H,hσ,hk,hgσ⟩ := tree ι p b h
  obtain ⟨A,_,ha,hs,hp⟩ := H univ (by simpa)
  obtain ⟨a,l,hl,hw⟩ := hs.window hσ hd
  obtain ⟨f,hf,hg⟩ := ha.interpolate_sign a l
  obtain ⟨s,c,hc,he,hu⟩ := hf
  have hb : (((k+1)*l:ℕ):ℝ) ≤ 4096 * √((Fintype.card ι:ℝ) * d) := by
    push_cast
    rw [Real.sqrt_mul (by positivity)]
    have hh : ((k:ℝ)+1)*σ ≤ 14*(9:ℝ)^h := by
      calc
        _ ≤ (14*(3:ℝ)^h)*3^h :=
          mul_le_mul (by linarith only [hk]) (by linarith [show (0:ℝ) < 3^h by positivity])
            (by linarith) (by positivity)
        _ = _ := by rw [mul_assoc,← mul_pow];norm_num
    have hx : ((k:ℝ)+1)*σ ≤ 14*9*√(Fintype.card ι:ℝ) := by linarith only [hh,h₂]
    calc
      _ ≤ ((k:ℝ)+1)*(10*σ*√d) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 10*(((k:ℝ)+1)*σ)*√d := by ring
      _ ≤ 4096*√(Fintype.card ι:ℝ)*√d := mul_le_mul_of_nonneg_right
        (by linarith [Real.sqrt_nonneg (Fintype.card ι:ℝ)]) (Real.sqrt_nonneg _)
      _ = _ := by ring
  refine ⟨s,c,?_,?_,?_⟩
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb)
    rw [Real.rpow_natCast]
    exact_mod_cast hc
  · intro S hS
    exact le_trans (by exact_mod_cast he S hS) hb
  · refine le_trans ?_ hw
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (Law.independent p).nonneg z)
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro hgood
    apply (mem_filter.mp hz).2
    exact (hu (b ∘ z)).symm.trans ((hg (b ∘ z) hgood.1 hgood.2).trans (hp (b ∘ z)))

/-- Arbitrary, not necessarily equal, success probabilities in the unit interval. -/
def bernoulli (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) : Law Bool where
  mass z := if z then q else 1-q
  nonneg z := by cases z;exact sub_nonneg.mpr hq.2;exact hq.1
  total := by simp

/-- Lemma 4.1. The error is the mass of the disagreement set under the
    product of the given Bernoulli laws, including degenerate coordinates. -/
theorem sparse_parity (q : ι → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) (hhalf : ε ≤ 1/2) :
    ∃ (s : Finset (Finset ι)) (c : Finset ι → ZMod 3),
      (s.card : ℝ) ≤ (2:ℝ) ^ (4096 * Real.sqrt ((Fintype.card ι:ℝ) * logb 2 (1/ε))) ∧
      (∀ S ∈ s, (S.card : ℝ) ≤ 4096 * Real.sqrt ((Fintype.card ι:ℝ) * logb 2 (1/ε))) ∧
      (∑ z : ι → Bool with
        (∑ S ∈ s, c S * ∏ i ∈ S, if z i then (1 : ZMod 3) else 0) ≠
        (∏ i, if z i then (-1 : ZMod 3) else 1),
          ∏ i, if z i then q i else 1-q i) ≤ ε := by
  by_cases hn : 0 < Fintype.card ι
  · have hd : 1 ≤ logb 2 (1/ε) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by positivity),
          Real.rpow_one,le_div_iff₀ hε]
      linarith
    have hh := approx_product (fun i => bernoulli (q i) (hq i)) id hn hd
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity),inv_div,div_one] at hh
    exact hh
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    refine ⟨{∅},fun _ => 1,?_,?_,?_⟩
    · simp
    · simp
    · simpa using hε.le

/-- Uniform samples used for the Walsh rank and sparse correction bounds. -/
theorem approx [Nonempty Ω] (b : Ω → Bool) (hn : 0 < Fintype.card ι) {d : ℝ} (hd : 1 ≤ d) :
    ∃ (s : Finset (Finset ι)) (c : Finset ι → ZMod 3),
      (s.card : ℝ) ≤ (2:ℝ) ^ (4096 * Real.sqrt ((Fintype.card ι:ℝ) * d)) ∧
      (∀ S ∈ s, (S.card : ℝ) ≤ 4096 * Real.sqrt ((Fintype.card ι:ℝ) * d)) ∧
      ((Finset.univ.filter fun z : ι → Ω =>
        (∑ S ∈ s, c S * ∏ i ∈ S, if b (z i) then (1 : ZMod 3) else 0) ≠
        ∏ i, if b (z i) then (-1 : ZMod 3) else 1).card : ℝ) ≤
        (Fintype.card (ι → Ω) : ℝ) * (2:ℝ)^(-d) := by
  let u : Law Ω := {
    mass := fun _ => (Fintype.card Ω:ℝ)⁻¹
    nonneg := fun _ => by positivity
    total := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)] }
  obtain ⟨s,c,hc,he,hw⟩ := approx_product (fun _ => u) b hn hd
  refine ⟨s,c,hc,he,?_⟩
  have hu (z : ι → Ω) : (Law.independent (fun _ : ι => u)).mass z =
      (Fintype.card (ι → Ω):ℝ)⁻¹ := by
    simp [Law.independent,u]
  simp only [hu,sum_const,nsmul_eq_mul,← div_eq_mul_inv] at hw
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hw

#print axioms sparse_parity
#print axioms approx
end RectangleRigidity.Parity
