import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The ceiling and limiting step of Lemma 6.1. For the k-fold product
    the dimension is N^k and the covered fraction is g^k. The ceiling in
    the number of translates costs at most log₂(2 + k log N). -/
namespace RectangleRigidity
open Real

private theorem cover_length {N g : ℝ} (hN : 1 ≤ N) (hg : 0 < g) (hg' : g ≤ 1)
    (k : ℕ) :
    ∃ l : ℕ, N^k * (1-g^k)^l < 1 ∧ 0 < (l:ℝ)*g^k ∧ (l:ℝ)*g^k ≤ 2 + k*log N := by
  have hN₀ : 0 < N := by linarith
  have hlog := Real.log_nonneg hN
  have hgk : 0 < g^k := by positivity
  have hgk' : g^k ≤ 1 := pow_le_one₀ hg.le hg'
  let t := (1 + k*log N)/g^k
  let l := ⌈t⌉₊
  have ht : 0 ≤ t := by unfold t; positivity
  have hlo : 1 + k*log N ≤ (l:ℝ)*g^k := (div_le_iff₀ hgk).mp (Nat.le_ceil t)
  have hhi : (l:ℝ)*g^k < (t+1)*g^k :=
    mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one ht) hgk
  unfold t at hhi
  rw [add_mul, div_mul_cancel₀ _ hgk.ne', one_mul] at hhi
  refine ⟨l,?_, lt_of_lt_of_le (by positivity) hlo, by linarith only [hhi,hgk']⟩
  have he : 1-g^k ≤ exp (-(g^k)) := by linarith only [Real.add_one_le_exp (-(g^k))]
  calc
    _ ≤ N^k * exp (-(g^k))^l := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hgk') he l) (by positivity)
    _ = exp (k*log N + l*(-(g^k))) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hN₀,Real.exp_nat_mul]
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hlo])

/-- A finite witness to the negligible logarithmic overhead. We only
    need one sufficiently large positive integer for each ε. -/
private theorem cover_overhead {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ p : ℕ, logb 2 (2+(p+1:ℝ)*c) < (p+1:ℝ)*ε := by
  let a := log 2 * ε / 2
  have ha : 0 < a := by
    have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold a
    positivity
  obtain ⟨p,hp⟩ := exists_nat_gt ((2+c)/a^2)
  let t : ℝ := p+1
  have ht : 1 ≤ t := by unfold t; simp
  have ht₀ : 0 < t := by linarith
  have hb : 2+c < t*a^2 :=
    (div_lt_iff₀ (by positivity : 0 < a^2)).mp (by unfold t; linarith only [hp])
  have hsq : 2+t*c < (t*a)^2 := by
    linarith only [ht,mul_lt_mul_of_pos_left hb ht₀]
  refine ⟨p,(Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr ?_⟩
  change 2+t*c < (2:ℝ)^(t*ε)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    show log 2 * (t*ε) = t*a + t*a by unfold a; ring, Real.exp_add, ← sq]
  exact hsq.trans_le (pow_le_pow_left₀ (by positivity)
    (show t*a ≤ exp (t*a) by linarith only [Real.add_one_le_exp (t*a)]) 2)

/-- Divide the tensor inequality by the power and remove the ceiling cost. -/
theorem tensor_limit {N R P Q T : ℝ} (hN : 1 ≤ N) (hR : 0 < R) (hR' : R < N)
    (hQ : 0 < Q) (h : ∀ (p l : ℕ), N^(p+1) * (1-((N-R)/N)^(p+1))^l < 1 →
      (p+1:ℝ)*P ≤ Q * logb 2 ((l:ℝ)*(2*R)^(p+1)) + (p+1:ℝ)*T) :
    P ≤ Q*logb 2 (2*R/(1-R/N)) + T := by
  have hN₀ : 0 < N := by linarith
  let g := (N-R)/N
  have hg : 0 < g := div_pos (sub_pos.mpr hR') hN₀
  have hg' : g ≤ 1 := (div_le_one hN₀).mpr (by linarith)
  rw [show 1-R/N = g by unfold g; rw [sub_div,div_self hN₀.ne']]
  by_contra! hlarge
  let ε := (P-(Q*logb 2 (2*R/g) + T))/Q
  have hε : 0 < ε := div_pos (sub_pos.mpr hlarge) hQ
  obtain ⟨p,hp⟩ := cover_overhead (Real.log_nonneg hN) hε
  obtain ⟨l,hgood,hpos,hsize⟩ := cover_length hN hg hg' (p+1)
  have hh := h p l hgood
  have hid : (l:ℝ)*(2*R)^(p+1) = ((l:ℝ)*g^(p+1))*(2*R/g)^(p+1) := by
    rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ hg.ne']
  rw [hid,Real.logb_mul hpos.ne' (by positivity),Real.logb_pow] at hh
  push_cast at hh hsize
  have he := (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hpos hsize).trans_lt hp
  have hcost := mul_lt_mul_of_pos_left he hQ
  have hid' : Q*ε = P-(Q*logb 2 (2*R/g) + T) := mul_div_cancel₀ _ hQ.ne'
  linarith only [hh,hcost,congrArg (fun z : ℝ => ((p:ℝ)+1)*z) hid']

#print axioms tensor_limit
end RectangleRigidity
