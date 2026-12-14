import NearHalfMix
import ErrorAndSparsity

/-! Approximate each block with error 1/8. For k blocks of sizes differing
    by at most one the normalized correlation is at least 2^(-k). -/
namespace RectangleRigidity.NearHalf
open Formula ErrorLower ErrorUpper Real
noncomputable section

private theorem base {n a : ℕ} (hn : 0 < n) (hna : n ≤ a+1) :
    ∃ A : Table n, (A.rank:ℝ) ≤ (2:ℝ)^(8192 * √((a:ℝ)+1)) ∧
      (1/2:ℝ) * (4:ℝ)^n ≤ score A := by
  obtain ⟨s,c,hc,_,he⟩ := pair_approx hn (show (1:ℝ) ≤ 3 by norm_num)
  have hcard : (Fintype.card (Sample n) : ℝ) = (4:ℝ)^n := by simp [Sample, Coordinate]
  rw [hcard, ← approx_edits] at he
  norm_num at he
  refine ⟨approxMatrix s c, ?_, le_trans ?_ (score_lower _)⟩
  · have ht : √((n:ℝ)*3) ≤ 2*√((a:ℝ)+1) := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      have hh : (n:ℝ) ≤ a+1 := by exact_mod_cast hna
      exact ⟨by positivity, by linarith⟩
    exact ((Nat.cast_le.mpr (approx_rank s c)).trans hc).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  · have h₃ : (4:ℝ)/3 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have hd : (3:ℝ)/4 * 4^n ≤ (4:ℝ)^n - 2 * edits (walsh n F) (approxMatrix s c) :=
      by linarith only [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ √3/2))
    linarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : (0:ℝ) ≤ 4^n)]

private theorem balanced {k n a : ℕ} (ha : 0 < a) (hk : 0 < k)
    (hl : k*a ≤ n) (hu : n ≤ k*(a+1)) :
    ∃ A : Table n, (A.rank:ℝ) ≤ k * (2:ℝ)^(8192 * √((a:ℝ)+1)) ∧
      (1/2:ℝ)^k * (4:ℝ)^n ≤ score A := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [Nat.succ_mul] at hl hu
    by_cases hz : k = 0
    · subst k
      simp only [zero_mul,zero_add] at hl hu
      simpa using base (ha.trans_le hl) hu
    obtain ⟨m,r,rfl,hm,hm',hr,hr'⟩ :
        ∃ m r : ℕ, n = m+r ∧ a ≤ m ∧ m ≤ a+1 ∧ k*a ≤ r ∧ r ≤ k*(a+1) := by
      by_cases he : n ≤ k*(a+1)+a
      · exact ⟨a,n-a,by omega,le_rfl,by omega,by omega,by omega⟩
      · have hka : k*a ≤ k*(a+1) := Nat.mul_le_mul_left k (Nat.le_succ a)
        exact ⟨a+1,n-(a+1),by omega,by omega,le_rfl,by omega,by omega⟩
    obtain ⟨A,hA,sA⟩ := base (ha.trans_le hm) hm'
    obtain ⟨B,hB,sB⟩ := ih (by omega) hr hr'
    obtain ⟨C,hC,sC⟩ := join_score A B
    refine ⟨C,?_,?_⟩
    · have hrank : (C.rank:ℝ) ≤ A.rank+(B.rank:ℝ) := by exact_mod_cast hC
      rw [Nat.cast_succ]
      linarith only [hrank,hA,hB]
    · rw [← sC, pow_add (4:ℝ) m r, pow_succ (1/2:ℝ) k]
      have hs := mul_le_mul sA sB (by positivity) (le_trans (by positivity) sA)
      linarith only [hs]

/-- The number of blocks is arbitrary, with lengths ⌊n/k⌋ or ⌊n/k⌋+1.
    Their approximants are added, before the single final majority step. -/
theorem rate {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    ∃ A : Table n, (A.rank:ℝ) ≤ k * (2:ℝ)^(16384 * √((n:ℝ)/k)) ∧
      (1/2:ℝ)^k * (4:ℝ)^n ≤ score A := by
  have ha : 0 < n / k := Nat.div_pos hn hk
  have hlo : k * (n/k) ≤ n := Nat.mul_div_le n k
  have hhi : n ≤ k*(n/k+1) := by
    have hh := Nat.mod_add_div n k
    have hm := Nat.mod_lt n hk
    rw [mul_add,mul_one]
    omega
  obtain ⟨A,hA,sA⟩ := balanced ha hk hlo hhi
  refine ⟨A,hA.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),sA⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hk' : 0 < (k:ℝ) := by positivity
  have hh : ((n/k:ℕ):ℝ) + 1 ≤ 4*((n:ℝ)/k) := by
    rw [← mul_div_assoc, le_div_iff₀ hk']
    have hl : (k:ℝ)*((n/k:ℕ):ℝ) ≤ n := by exact_mod_cast hlo
    have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs : √(((n/k:ℕ):ℝ)+1) ≤ 2*√((n:ℝ)/k) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith⟩
  linarith

#print axioms rate
end
end RectangleRigidity.NearHalf
