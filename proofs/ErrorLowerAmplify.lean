import ErrorLowerMajority
import ParityConcentration

/-! One majority of independent corrected translates. The Hoeffding
    estimate is pointwise. No independence across entries is needed. -/
namespace RectangleRigidity.ErrorLower
open Formula Real Finset
noncomputable section
variable {n k : ℕ} {ε₀ : ℝ}

/-- Exponential moment of one binary error, shifted by the voting threshold. -/
private theorem moment {I : Type} [Fintype I] [Nonempty I] (e : I → ℕ)
    (he : ∀ i, e i ≤ 1) (hm : (∑ i, (e i:ℝ)) ≤ ε₀ * (Fintype.card I:ℝ))
    (hε : ε₀ < 1/2) :
    let δ := 1/2-ε₀
    ∑ i, exp (4*δ*((e i:ℝ)-1/2)) ≤ (Fintype.card I:ℝ) * exp (-2*δ^2) := by
  intro δ
  let N := (Fintype.card I:ℝ)
  have hn : 0 < N := by unfold N; positivity
  let p : Parity.Law I := {
    mass := fun _ => N⁻¹
    nonneg := fun _ => by positivity
    total := by rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hn.ne'] }
  let μ := p.mean (fun i => (e i:ℝ))
  have hμ : μ ≤ ε₀ := by
    change (∑ i, N⁻¹ * (e i:ℝ)) ≤ ε₀
    rw [← mul_sum, inv_mul_le_iff₀ hn, mul_comm]
    exact hm
  have ht : 0 < δ := sub_pos.mpr hε
  have hg := Parity.subG_bit (P:=p) he (4*δ)
  change (∑ i, N⁻¹ * exp (4*δ*((e i:ℝ)-μ))) ≤ _ at hg
  rw [← mul_sum,inv_mul_le_iff₀ hn] at hg
  calc
    _ = (∑ i, exp (4*δ*((e i:ℝ)-μ))) * exp (4*δ*(μ-1/2)) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [← exp_add]; congr 1; ring
    _ ≤ N * exp ((4*δ*(1/2))^2/2) * exp (4*δ*(μ-1/2)) :=
      mul_le_mul_of_nonneg_right hg (exp_pos _).le
    _ ≤ N * exp (-2*δ^2) := by
      rw [mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ hn.le
      apply exp_le_exp.mpr
      have hδ : μ-1/2 ≤ -δ := by unfold δ;linarith
      linarith only [mul_le_mul_of_nonneg_left hδ ht.le]

private theorem pair_card (n : ℕ) : (Fintype.card (Pair n) : ℝ) = (4:ℝ)^n := by
  simp [Pair, Bits, ZMod.card, ← mul_pow]

/-- Hoeffding's bound for the probability of a wrong majority at one entry.
    Expanding a product of sums samples the k translates independently. -/
theorem trial_sum (A : Table n) (z : Pair n)
    (he : (edits (walsh n F) A : ℝ) ≤ ε₀ * (4:ℝ)^n) (hε : ε₀ < 1/2) :
    ∑ d : Votes n k, err (trial A d) z ≤
      (Fintype.card (Votes n k) : ℝ) * exp (-2*(1/2-ε₀)^2)^k := by
  let δ := 1/2-ε₀
  let e := fun i : Pair n => if walsh n F (z+i).1 (z+i).2 = A (z+i).1 (z+i).2 then 0 else 1
  have ee (i : Pair n) : (e i:ℝ) = err A (z+i) := by
    unfold e err wrong;split <;> simp
  have hm : (∑ i, (e i:ℝ)) ≤ ε₀ * (Fintype.card (Pair n):ℝ) := by
    simp_rw [ee]
    rw [show ∑ i, err A (z+i) = (edits (walsh n F) A : ℝ) from
      (Equiv.sum_comp (Equiv.addLeft z) (err A)).trans (sum_err A),pair_card]
    exact he
  let g := fun i : Pair n => exp (4*δ*((e i:ℝ)-1/2))
  have hg := moment e (by intro i; unfold e;split <;> decide) hm hε
  have hx (d : Votes n k) : err (trial A d) z ≤ ∏ i, g (d i) := by
    by_cases h : (∑ i, err A (z+d i)) < (k:ℝ)/2
    · unfold err wrong
      rw [ite_eq_left (trial_correct A d z h)]
      exact prod_nonneg (fun _ _ => (exp_pos _).le)
    have he' : err (trial A d) z ≤ 1 := by unfold err wrong;split <;> norm_num
    refine he'.trans ?_
    unfold g
    rw [← Real.exp_sum,Real.one_le_exp_iff,← mul_sum,sum_sub_distrib]
    refine mul_nonneg (by unfold δ; linarith) (sub_nonneg.mpr ?_)
    simpa only [ee,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv,one_mul]
      using (le_of_not_gt h)
  apply (sum_le_sum fun d _ => hx d).trans
  rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Pair n) => g i), prod_const,card_univ,Fintype.card_fin]
  have hb := pow_le_pow_left₀ (show 0 ≤ ∑ i, g i from
    sum_nonneg (fun i _ => (exp_pos _).le)) hg k
  rwa [mul_pow, ← Nat.cast_pow,show Fintype.card (Pair n)^k = Fintype.card (Votes n k)
      by simp [Votes]] at hb

theorem select_trial (A : Table n)
    (he : (edits (walsh n F) A : ℝ) ≤ ε₀ * (4:ℝ)^n) (hε : ε₀ < 1/2)
    (hk : exp (-2*(1/2-ε₀)^2)^k ≤ 1/512) :
    ∃ d : Votes n k, (edits (walsh n F) (trial A d) : ℝ) ≤ (4:ℝ)^n/512 := by
  have hsum : (∑ d : Votes n k, (edits (walsh n F) (trial A d) : ℝ)) ≤
      ∑ _d : Votes n k, (4:ℝ)^n/512 := by
    simp_rw [← sum_err (trial A _)]
    rw [sum_comm]
    apply (sum_le_sum (fun z _ => trial_sum A z he hε)).trans
    simp only [sum_const,card_univ,nsmul_eq_mul,pair_card]
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq ?_
    ring
  obtain ⟨d,_,hd⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨d,hd⟩

#print axioms trial_sum
#print axioms select_trial
end
end RectangleRigidity.ErrorLower
