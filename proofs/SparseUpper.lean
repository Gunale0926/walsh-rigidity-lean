import SparseUpperSupport

/-! The upper bound in Theorem 1.6 from the uniform sparse parity lemma. -/
namespace RectangleRigidity
noncomputable section
open Finset

private theorem sum_cost_le {k l : ℕ} (hl : l ≤ 1)
    (s : Finset (Finset (Fin k))) {t : ℝ} (ht : 1 ≤ t)
    (hs : (s.card : ℝ) ≤ (2 : ℝ)^t) (hdeg : ∀ S ∈ s, (S.card : ℝ) ≤ t) :
    ((∑ S ∈ s, 4^S.card * 2^l : ℕ) : ℝ) ≤ (2 : ℝ)^(4*t) := by
  have hterm (S : Finset (Fin k)) (hS : S ∈ s) :
      (4 : ℝ)^S.card * 2^l ≤ (2 : ℝ)^(3*t) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hl' : (l : ℝ) ≤ 1 := by exact_mod_cast hl
    push_cast
    linarith [hdeg S hS]
  push_cast
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 2^(3*t))).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), show t+3*t = 4*t by ring]

/-- Every real rank budget in Theorem 1.6, with C = 4 C₀.
    The only input is the uniform-bit specialization of the sparse parity lemma. -/
theorem walsh_sparse_upper {C₀ : ℝ} (hC : 1 ≤ C₀) (poly : SparseParityUniform C₀)
    {n : ℕ} {d : ℝ} (hn : 3 ≤ n) (hd : 2 ≤ d) (_hdn : d ≤ n) :
    ∃ A : Matrix (Bits n) (Bits n) (ZMod 3),
      (A.rank : ℝ) ≤ (2 : ℝ)^((n : ℝ) - d) ∧
      (∀ x, ((univ.filter fun y => walsh n (ZMod 3) x y ≠ A x y).card : ℝ) ≤
        (2 : ℝ)^(4*C₀*Real.sqrt (n*d))) ∧
      (∀ y, ((univ.filter fun x => walsh n (ZMod 3) x y ≠ A x y).card : ℝ) ≤
        (2 : ℝ)^(4*C₀*Real.sqrt (n*d))) := by
  let k := n / 2
  let l := n % 2
  have hl : l ≤ 1 := by omega
  have hsplit : n = 2*k + l := by omega
  have hs : (n : ℝ) = 2*k + l := by exact_mod_cast hsplit
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : 0 ≤ d := by linarith
  have hu : 1 ≤ Real.sqrt (n*d) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  by_cases hdk : d < k
  · obtain ⟨s, c, hcount, hdeg, herr⟩ := poly k d hd hdk
    obtain ⟨A, hrank, hrow, hcol⟩ := SparseUpper.walsh_of_polynomial hsplit s c
    have hmono : C₀ * Real.sqrt (k*d) ≤ C₀ * Real.sqrt (n*d) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ n by omega)) hd0
    have bound := sum_cost_le hl s (one_le_mul_of_one_le_of_one_le hC hu)
      (hcount.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hmono))
      (fun S hS => (hdeg S hS).trans hmono)
    rw [← mul_assoc] at bound
    refine ⟨A, ?_, fun x => (Nat.cast_le.mpr (hrow x)).trans bound,
      fun y => (Nat.cast_le.mpr (hcol y)).trans bound⟩
    refine (Nat.cast_le.mpr hrank).trans ?_
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right herr (by positivity)).trans ?_
    rw [← pow_add, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  · have hsize : (n : ℝ) ≤ 4*d := by
      have hl' : (l : ℝ) ≤ 1 := by exact_mod_cast hl
      linarith
    have he : (n : ℝ) ≤ 2 * Real.sqrt (n*d) := by
      have sq := Real.sq_sqrt (show (0:ℝ) ≤ n*d by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have trivial_bound (s : Finset (Bits n)) :
        (s.card : ℝ) ≤ (2 : ℝ)^(4*C₀*Real.sqrt (n*d)) := by
      refine (Nat.cast_le.mpr (card_le_univ s)).trans ?_
      rw [show Fintype.card (Bits n) = 2^n by simp [Bits, ZMod.card],
        Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    refine ⟨0, ?_, fun _ => trivial_bound _, fun _ => trivial_bound _⟩
    simp only [Matrix.rank_zero, Nat.cast_zero]
    positivity

#print axioms walsh_sparse_upper
end
end RectangleRigidity
