import MatrixRigidity
import SharpBounds

/-!
Use the same matrix prices for all rectangles, then apply the two
bisector estimates from SharpBounds. The cardinality, rank, and
edit count are ordinary matrix quantities. The powers in the variable
bounds are real powers of two.
-/
namespace RectangleRigidity
open RigidityCurve
noncomputable section
open scoped Classical

variable {ι K : Type} [Fintype ι] [Field K]
variable {P : Matrix ι ι K → ℝ → ℝ → ℝ}

private theorem admissible_parameters {m a : ℝ} (ha : 1 ≤ a)
    (ha' : 10*a ≤ Real.sqrt m) :
    0 < m ∧ 0 ≤ a * Real.sqrt m / m ∧ 0 ≤ 1 - 9*a^2/m := by
  have hm : 0 < m := Real.sqrt_pos.mp (by linarith)
  have ha0 : 0 < a := by linarith
  refine ⟨hm, by positivity, sub_nonneg.mpr ((div_le_one hm).mpr ?_)⟩
  have h := pow_le_pow_left₀ (show 0 ≤ 10*a by positivity) ha' 2
  rw [Real.sq_sqrt hm.le] at h
  nlinarith only [h, sq_nonneg a]

theorem matrix_low {m a : ℝ} (hP : MatrixLaws P)
    (hlog : Real.logb 2 (Fintype.card ι : ℝ) = m)
    (ha : 1 ≤ a) (ha' : 10*a ≤ Real.sqrt m)
    (H A : Matrix ι ι K) (hH : H ≠ 0) (hsat : Saturated P H m)
    (hrank : (A.rank : ℝ) ≤ (2:ℝ) ^ (a * Real.sqrt m)) :
    (2:ℝ) ^ (2*m - 9*a^2) < (edits H A : ℝ) := by
  obtain ⟨hm,hp,hq⟩ := admissible_parameters ha ha'
  by_contra! hsmall
  apply low_exclusion ha ha'
  apply price_to_test
  apply matrix_price_bounds hP hlog hm.le hp hq H A hH hsat
  · rwa [mul_div_cancel₀ _ hm.ne']
  · rwa [show m * (1 + (1 - 9*a^2/m)) = 2*m - 9*a^2 by field_simp; ring]

theorem matrix_high {m a : ℝ} (hP : MatrixLaws P)
    (hlog : Real.logb 2 (Fintype.card ι : ℝ) = m)
    (ha : 1 ≤ a) (ha' : 10*a ≤ Real.sqrt m)
    (H A : Matrix ι ι K) (hH : H ≠ 0) (hsat : Saturated P H m)
    (hrank : (A.rank : ℝ) ≤ (2:ℝ) ^ (m - 9*a^2)) :
    (2:ℝ) ^ (m + a * Real.sqrt m) < (edits H A : ℝ) := by
  obtain ⟨hm,hp,hq⟩ := admissible_parameters ha ha'
  by_contra! hsmall
  apply high_exclusion ha ha'
  apply price_to_test
  apply matrix_price_bounds hP hlog hm.le hq hp H A hH hsat
  · rwa [show m * (1 - 9*a^2/m) = m - 9*a^2 by field_simp]
  · rwa [show m * (1 + a*Real.sqrt m/m) = m + a*Real.sqrt m by field_simp]

/-- Exact natural-number form of an edit fraction strictly above 1/512. -/
theorem edits_of_nine {s n : ℕ}
    (h : (2:ℝ) ^ (2*(n:ℝ) - 9) < (s:ℝ)) : 4^n < 512 * s := by
  have e : (2:ℝ) ^ (2*(n:ℝ) - 9) = 4^n / 512 := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [e, div_lt_iff₀ (by norm_num : (0:ℝ) < 512), mul_comm (s:ℝ)] at h
  exact_mod_cast h

theorem matrix_rigidity {n : ℕ} (hP : MatrixLaws P)
    (hn : 100 ≤ n) (hcard : Fintype.card ι = 2^n)
    (H A : Matrix ι ι K) (hH : H ≠ 0)
    (hsat : Saturated P H n)
    (hrank : (A.rank : ℝ) ≤ (2:ℝ) ^ Real.sqrt n) :
    4^n < 512 * edits H A := by
  have hlog : Real.logb 2 (Fintype.card ι : ℝ) = n := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one]
  have ht : 10 * (1:ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast hn
  apply edits_of_nine
  simpa using matrix_low hP hlog le_rfl ht H A hH hsat (by simpa using hrank)

/-- In characteristic three, Walsh is the sum of the all-ones matrix
    and the bit-valued inner product. This includes the algebraic closure
    of F₃, so the pricing and approximation may use the same field. -/
theorem bitIP_rigidity {n : ℕ} [CharP K 3]
    {Q : Matrix (Bits n) (Bits n) K → ℝ → ℝ → ℝ}
    (hQ : MatrixLaws Q) (hn : 100 ≤ n)
    (hsat : Saturated Q (walsh n K) n)
    (A : Matrix (Bits n) (Bits n) K)
    (hrank : (A.rank : ℝ) + 1 ≤ (2:ℝ) ^ (Real.sqrt n)) :
    4^n < 512 * edits (bitIP n K) A := by
  let J := Matrix.vecMulVec (fun _ : Bits n => (1:K)) (fun _ : Bits n => (1:K))
  have hj : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hw : walsh n K = bitIP n K + J := by
    ext x y
    simp only [walsh, bitIP, Matrix.of_apply, Matrix.add_apply, J, Matrix.vecMulVec_apply,
      mul_one]
    split
    · simp
    · linear_combination -(CharP.cast_eq_zero K 3)
  have hne : walsh n K ≠ 0 := by
    intro h
    have h' := congrArg (fun M : Matrix (Bits n) (Bits n) K => M 0 0) h
    simp [walsh] at h'
  have hc : Fintype.card (Bits n) = 2^n := by
    simp [Bits, ZMod.card]
  have hr : ((A+J).rank : ℝ) ≤ (2:ℝ) ^ (Real.sqrt n) := by
    refine le_trans ?_ hrank
    exact_mod_cast (rank_sum_le A J).trans (Nat.add_le_add_left hj _)
  have he : edits (walsh n K) (A + J) = edits (bitIP n K) A := by
    simp [hw, edits]
  rw [← he]
  exact matrix_rigidity hQ hn hc _ _ hne hsat hr

#print axioms matrix_low
#print axioms matrix_high
#print axioms matrix_rigidity
#print axioms bitIP_rigidity

end
end RectangleRigidity
