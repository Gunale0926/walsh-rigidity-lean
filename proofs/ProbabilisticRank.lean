import ErrorUpper

/-! The average-error and pointwise formulations of ternary Walsh rank.
    The pointwise model permits any finite sample space and real weights. -/
namespace RectangleRigidity.ProbabilisticRank
open Formula ErrorLower ErrorUpper
noncomputable section
variable {n r : ℕ} {ε : ℝ}

/-- Only positive-weight outcomes need to obey the rank bound. At each
    position, err is the indicator of a disagreement with the Walsh sign. -/
def Pointwise (n : ℕ) (ε : ℝ) (r : ℕ) : Prop :=
  ∃ (I : Type) (S : Finset I) (p : I → ℝ) (X : I → Table n),
    (∀ i ∈ S, 0 ≤ p i) ∧ (∑ i ∈ S, p i) = 1 ∧
    (∀ i ∈ S, 0 < p i → (X i).rank ≤ r) ∧
    ∀ z : Pair n, ∑ i ∈ S, p i * err (X i) z ≤ ε

def probRank (n : ℕ) (ε : ℝ) : ℕ := sInf {r : ℕ | Pointwise n ε r}

private theorem entry_count (n : ℕ) : (Fintype.card (Pair n) : ℝ) = (4:ℝ)^n := by
  simp [Pair, Bits, ZMod.card, ← mul_pow]

/-- Random row and column shifts spread a deterministic error budget uniformly. -/
theorem pointwise_of_edits (A : Table n) (hr : A.rank ≤ r)
    (he : (edits (walsh n F) A : ℝ) ≤ ε * (4:ℝ)^n) : Pointwise n ε r := by
  refine ⟨Pair n, Finset.univ, fun _ => ((4:ℝ)^n)⁻¹, shift A,
    fun _ _ => by positivity, ?_, fun d _ _ => (shift_sep A d).rank.trans hr, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, entry_count,
      mul_inv_cancel₀ (by positivity)]
  · intro z
    have hsum : ∑ d : Pair n, err A (z+d) = (edits (walsh n F) A : ℝ) :=
      (Equiv.sum_comp (Equiv.addLeft z) (err A)).trans (sum_err A)
    simp_rw [err_shift]
    rw [← Finset.mul_sum, hsum, inv_mul_le_iff₀ (by positivity), mul_comm]
    exact he

/-- Average the pointwise bound over entries. Some positive-weight
    outcome attains at most the resulting total edit budget. -/
theorem edits_of_pointwise (h : Pointwise n ε r) :
    ∃ A : Table n, A.rank ≤ r ∧ (edits (walsh n F) A : ℝ) ≤ ε * (4:ℝ)^n := by
  obtain ⟨I,S,p,X,hp,hp₁,hr,he⟩ := h
  have hsum : (∑ i ∈ S, p i * (edits (walsh n F) (X i) : ℝ)) ≤
      ∑ i ∈ S, p i * (ε * (4:ℝ)^n) := by
    rw [← Finset.sum_mul, hp₁, one_mul]
    simp_rw [← sum_err, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (fun z _ => he z)).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, entry_count, mul_comm]
  have hpos : ∃ i ∈ S, 0 < p i := by
    by_contra! hz
    exact (not_le.mpr zero_lt_one) (hp₁ ▸ Finset.sum_nonpos hz : (1:ℝ) ≤ 0)
  by_contra! hbad
  apply not_lt_of_ge hsum
  apply Finset.sum_lt_sum
  · intro i hi
    rcases (hp i hi).eq_or_lt with hz | hpi
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (hbad _ (hr i hi hpi)).le hpi.le
  · obtain ⟨i,hi,hpi⟩ := hpos
    exact ⟨i,hi,mul_lt_mul_of_pos_left (hbad _ (hr i hi hpi)) hpi⟩

theorem pointwise_iff :
    Pointwise n ε r ↔ ∃ A : Table n, A.rank ≤ r ∧
      (edits (walsh n F) A : ℝ) ≤ ε * (4:ℝ)^n :=
  ⟨edits_of_pointwise, fun ⟨A,hr,he⟩ => pointwise_of_edits A hr he⟩

/-- This equality includes zero error and holds at every input length. -/
theorem probRank_eq_minRank (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    probRank n ε = minRank n ε := by
  let T : Set ℕ := {k | ∃ A : Table n, (edits (walsh n F) A : ℝ) ≤ ε * (4:ℝ)^n ∧ A.rank = k}
  have hex : (edits (walsh n F) (walsh n F) : ℝ) ≤ ε * (4:ℝ)^n := by
    simp [edits]
    positivity
  have hmin : minRank n ε ∈ T :=
    Nat.sInf_mem (show T.Nonempty from ⟨_,walsh n F,hex,rfl⟩)
  obtain ⟨A,he,hr⟩ := hmin
  have hpoint := pointwise_of_edits A hr.le he
  refine le_antisymm (Nat.sInf_le hpoint) ?_
  have hp : Pointwise n ε (probRank n ε) :=
    Nat.sInf_mem (show {k | Pointwise n ε k}.Nonempty from ⟨_,hpoint⟩)
  obtain ⟨B,hB,hE⟩ := edits_of_pointwise hp
  exact (minRank_le B hE).trans hB

#print axioms pointwise_iff
#print axioms probRank_eq_minRank
end
end RectangleRigidity.ProbabilisticRank
