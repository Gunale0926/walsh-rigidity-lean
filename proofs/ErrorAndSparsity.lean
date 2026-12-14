import ParityApprox
import ErrorUpper
import SparseUpper

/-! Theorem 1.5 and the construction in Theorem 1.6. The same sparse parity
    theorem is applied to bit products and to uniform bits, respectively. -/
namespace RectangleRigidity
open Filter Real Finset

theorem pair_approx : ErrorUpper.PairApprox := by
  intro n hn d hd
  simpa only [Fintype.card_fin, ErrorUpper.eval, ErrorUpper.target] using!
    Parity.approx (ι := Fin n) ErrorUpper.overlap (by simpa using hn) hd

theorem walsh_rank_error {ε₀ : ℝ} (h₀ : 0 < ε₀) (h₁ : ε₀ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c * min (n:ℝ) (√(n * logb 2 (1/ε))) ≤ logb 2 (ErrorUpper.minRank n ε) ∧
      logb 2 (ErrorUpper.minRank n ε) ≤ 4096 * min (n:ℝ) (√(n * logb 2 (1/ε))) :=
  ErrorUpper.rank_vs_error pair_approx h₀ h₁

theorem sparse_parity_uniform : SparseParityUniform 4096 := by
  intro k d hd hk
  have h : 0 < Fintype.card (Fin k) := by rw [Fintype.card_fin]; exact_mod_cast (by linarith : (0:ℝ) < k)
  have hpow : ((Fintype.card (Fin k → Bool)):ℝ) * (2:ℝ)^(-d) = (2:ℝ)^((k:ℝ)-d) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,sub_eq_add_neg,
      Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
    norm_num
  have a := Parity.approx (ι := Fin k) (fun z : Bool => z) h (show 1 ≤ d by linarith)
  rw [hpow,Fintype.card_fin] at a
  exact a

theorem walsh_sparse_approximation {n : ℕ} {d : ℝ} (hn : 3 ≤ n) (hd : 2 ≤ d) (hdn : d ≤ n) :
    ∃ A : Matrix (Bits n) (Bits n) (ZMod 3),
      (A.rank : ℝ) ≤ (2 : ℝ)^((n : ℝ) - d) ∧
      (∀ x, ((univ.filter fun y => walsh n (ZMod 3) x y ≠ A x y).card : ℝ) ≤
        (2 : ℝ)^(16384*Real.sqrt (n*d))) ∧
      (∀ y, ((univ.filter fun x => walsh n (ZMod 3) x y ≠ A x y).card : ℝ) ≤
        (2 : ℝ)^(16384*Real.sqrt (n*d))) := by
  simpa only [show (4:ℝ)*4096 = 16384 by norm_num] using
    walsh_sparse_upper (by norm_num : (1:ℝ) ≤ 4096) sparse_parity_uniform hn hd hdn

#print axioms walsh_rank_error
#print axioms sparse_parity_uniform
#print axioms walsh_sparse_approximation
end RectangleRigidity
