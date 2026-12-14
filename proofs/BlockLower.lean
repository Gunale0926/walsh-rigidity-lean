import BlockLowerCount

/-! Apply the block count to the four or sixteen Walsh blocks. -/
namespace RectangleRigidity
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} {K : Type} [Field K]

private def firstBit (n : ℕ) : ZMod 2 × Bits n ≃ Bits (n+1) :=
  Fin.consEquiv fun _ : Fin (n+1) => ZMod 2

private def phase (K : Type) [Field K] (a b : ZMod 2) : K :=
  if a*b = 0 then 1 else -1

private theorem walsh_part (a b : ZMod 2) (x y : Bits n) :
    phase K a b * walsh (n+1) K (firstBit n (a, x)) (firstBit n (b, y)) =
      walsh n K x y := by
  let sign : ZMod 2 → K := fun z => if z = 0 then 1 else -1
  have h (u v : ZMod 2) : sign u * sign (u+v) = sign v := by
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h2 u with rfl | rfl <;> rcases h2 v with rfl | rfl <;>
      simp [sign, show (1:ZMod 2)+1 = 0 by decide]
  change sign (a*b) * sign (∑ i, firstBit n (a, x) i * firstBit n (b, y) i) = sign _
  rw [Fin.sum_univ_succ]
  exact h (a*b) (∑ i, x i * y i)

/-- Each prefix pair gives a signed Walsh block. Multiply the restricted
    approximant by its block sign and sum the four separate edit counts. -/
private theorem four_blocks (A : Matrix (Bits (n+1)) (Bits (n+1)) K) {s c : ℕ}
    (bound : ∀ B : Matrix (Bits n) (Bits n) K,
      B.rank ≤ A.rank → s ≤ c * edits (walsh n K) B) :
    4*s ≤ c * edits (walsh (n+1) K) A := by
  let e := firstBit n
  let f (a : ZMod 2) (x : Bits n) := e (a, x)
  let B (a b : ZMod 2) := phase K a b • A.submatrix (f a) (f b)
  have nz (a b : ZMod 2) : phase K a b ≠ 0 := by unfold phase; split <;> simp
  have hr (a b : ZMod 2) : (B a b).rank ≤ A.rank := by
    unfold B
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (nz a b))]
    exact Matrix.rank_submatrix_le _ _ _
  have edit (a b : ZMod 2) (x y : Bits n) :
      (walsh (n+1) K (e (a,x)) (e (b,y)) ≠ A (e (a,x)) (e (b,y))) ↔
        (walsh n K x y ≠ B a b x y) := by
    rw [← walsh_part (K := K) a b x y]
    exact not_congr (mul_right_inj' (nz a b)).symm
  have total : edits (walsh (n+1) K) A = ∑ a, ∑ b, edits (walsh n K) (B a b) := by
    unfold edits
    simp only [card_filter]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [sum_comm (s := (univ : Finset (ZMod 2)))]
    apply sum_congr rfl
    intro x _
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [edit]
  rw [total, mul_sum]
  have lower := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => bound (B a b) (hr a b)
  simpa only [← mul_sum, sum_const, card_univ, ZMod.card, smul_eq_mul, ← mul_assoc,
    show (2:ℕ)*2 = 4 by rfl] using lower

/-- Four blocks of order 2^(n-1), each requiring at least 9/16 of its
    order in edits even when rank exactly one half of that order is allowed. -/
theorem walsh_quarter_count (hK : ringChar K ≠ 2) (hn : 3 ≤ n)
    (A : Matrix (Bits n) (Bits n) K) (hr : A.rank ≤ 2^n / 4) :
    9 * 2^n ≤ 8 * edits (walsh n K) A := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2+1 := ⟨n-3, by omega⟩
  have hb (B : Matrix (Bits (m+2)) (Bits (m+2)) K) (hB : B.rank ≤ A.rank) :
      9 * 2^(m+2) ≤ 16 * edits (walsh (m+2) K) B := by
    have hr' : B.rank + 2*2^m ≤ 2^(m+2) := by
      rw [pow_succ, pow_add] at hr
      rw [pow_add]
      omega
    have hc := walsh_block_count hK B hr'
    rw [show (2*2^m : ℕ)^2 = (2^m)^2 * 4 by ring, Nat.mul_div_cancel _ (by decide : 0 < 4),
      pow_add] at hc
    rw [pow_add]
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^m by positivity)
    nlinarith only [hc]
  have h := four_blocks A hb
  rw [pow_succ]
  omega

/-- Two applications of the four-block decomposition suffice at one eighth rank. -/
theorem walsh_eighth_count (hK : ringChar K ≠ 2) (hn : 3 ≤ n)
    (A : Matrix (Bits n) (Bits n) K) (hr : A.rank ≤ 2^n / 8) :
    2 * 2^n ≤ edits (walsh n K) A := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1+1+1 := ⟨n-3, by omega⟩
  have h : 4 * (4 * 2^m) ≤ 1 * edits (walsh (m+1+1+1) K) A := by
    apply four_blocks
    intro B hB
    apply four_blocks
    intro D hD
    rw [one_mul]
    apply walsh_rank_drop hK
    simp only [pow_succ] at hr ⊢
    omega
  simp only [pow_succ]
  omega

/-- For n ≥ 4 all sixteen blocks have order divisible by four, so the
    sharper estimate for each block gives a factor of 9/4 overall. -/
theorem walsh_eighth_count_strong (hK : ringChar K ≠ 2) (hn : 4 ≤ n)
    (A : Matrix (Bits n) (Bits n) K) (hr : A.rank ≤ 2^n / 8) :
    9 * 2^n ≤ 4 * edits (walsh n K) A := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have h : 4 * (9 * 2^m) ≤ 8 * edits (walsh (m+1) K) A := by
    apply four_blocks
    intro B hB
    apply walsh_quarter_count hK (by omega)
    rw [pow_succ] at hr
    omega
  rw [pow_succ]
  omega

#print axioms walsh_eighth_count_strong
#print axioms walsh_quarter_count
#print axioms walsh_eighth_count
end
end RectangleRigidity
