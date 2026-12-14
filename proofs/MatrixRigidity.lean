import Curve
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
The numerical input of the rectangle test follows from a single assignment
of matrix prices. All inequalities below apply to the same decomposition H = A + E.
-/
namespace RectangleRigidity

noncomputable section
open scoped Classical

variable {ι K : Type} [Fintype ι] [Field K]

def nnz (M : Matrix ι ι K) : ℕ :=
  ∑ i : ι, (Finset.univ.filter fun j : ι => M i j ≠ 0).card

def edits (H A : Matrix ι ι K) : ℕ :=
  ∑ i : ι, (Finset.univ.filter fun j : ι => H i j ≠ A i j).card

theorem nnz_sub (H A : Matrix ι ι K) : nnz (H - A) = edits H A := by
  simp [nnz, edits, sub_ne_zero]


open RigidityCurve

/-- A single price system. The exponential addition law is used at every positive
    rectangle, including the transposed test for high ranks. -/
structure MatrixLaws (P : Matrix ι ι K → ℝ → ℝ → ℝ) : Prop where
  split (M) (hm : M ≠ 0) (L W l w : ℝ) :
    P M (L+l) (W+w) ≤ P M L W + P M l w
  upper (M) (hm : M ≠ 0) (L W : ℝ) (hL : 0 ≤ L) (hW : 0 ≤ W) :
    P M L W ≤ Real.logb 2 (Fintype.card ι : ℝ) * (L + Real.sqrt (L^2 + W^2))
  support (M) (hm : M ≠ 0) (L : ℝ) (hL : 0 ≤ L) :
    P M L 0 ≤ L * Real.logb 2 (nnz M : ℝ)
  rank (M) (hm : M ≠ 0) (W : ℝ) (hW : 0 ≤ W) :
    P M 0 W ≤ W * Real.logb 2 (M.rank : ℝ)
  sum (A E) (ha : A ≠ 0) (he : E ≠ 0) (hne : A + E ≠ 0)
      (L W : ℝ) (hL : 0 < L) (hW : 0 < W) :
    (2:ℝ) ^ (P (A+E) L W / (L+W)) ≤
      (2:ℝ) ^ (P A L W / (L+W)) + (2:ℝ) ^ (P E L W / (L+W))

/-- A saturated matrix attains the universal price at every positive rectangle. -/
def Saturated (P : Matrix ι ι K → ℝ → ℝ → ℝ) (H : Matrix ι ι K) (m : ℝ) : Prop :=
  ∀ L W : ℝ, 0 < L → 0 < W → P H L W = m * (L + Real.sqrt (L^2 + W^2))

variable {P : Matrix ι ι K → ℝ → ℝ → ℝ}

/-- Only on the right of the addition law, a zero summand may be assigned
    price zero (exponential value one). -/
def extendPrice (P : Matrix ι ι K → ℝ → ℝ → ℝ) (M : Matrix ι ι K) (L W : ℝ) : ℝ :=
  if M = 0 then 0 else P M L W

private theorem sum_extend (hP : MatrixLaws P) (A E : Matrix ι ι K)
    (hne : A + E ≠ 0) (L W : ℝ) (hL : 0 < L) (hW : 0 < W) :
    (2:ℝ) ^ (P (A+E) L W / (L+W)) ≤
      (2:ℝ) ^ (extendPrice P A L W / (L+W)) + (2:ℝ) ^ (extendPrice P E L W / (L+W)) := by
  by_cases ha : A = 0
  · subst A
    rw [zero_add] at hne ⊢
    simp [extendPrice, hne]
  by_cases he : E = 0
  · subst E
    simp [extendPrice, ha]
  simpa [extendPrice, ha, he] using hP.sum A E ha he hne L W hL hW

/-- Turn the two bounds on ordinary rank and number of edits into the exact
    hypotheses of the scalar test. This includes zero rank and zero edits. -/
theorem matrix_price_bounds {m p q : ℝ} (hP : MatrixLaws P)
    (hlog : Real.logb 2 (Fintype.card ι : ℝ) = m)
    (hm : 0 ≤ m) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (H A : Matrix ι ι K) (hH : H ≠ 0) (hsat : Saturated P H m)
    (hrank : (A.rank : ℝ) ≤ (2:ℝ) ^ (m*p))
    (hedits : (edits H A : ℝ) ≤ (2:ℝ) ^ (m*(1+q))) :
    PriceBounds m p q := by
  let E := H - A
  have heq : A + E = H := add_sub_cancel _ _
  intro L W hL hW
  refine ⟨extendPrice P A L W, extendPrice P E L W, ?_, ?_, ?_⟩
  · have hne : A + E ≠ 0 := heq ▸ hH
    have h := sum_extend hP A E hne L W hL hW
    rw [heq, hsat L W hL hW] at h
    exact h
  · intro u hu hu'
    have hw := sub_nonneg.mpr hu'
    by_cases ha : A = 0
    · simp only [extendPrice, ite_eq_left ha]
      positivity
    rw [extendPrice, ite_eq_right ha]
    have hr : Real.logb 2 (A.rank : ℝ) ≤ m*p := by
      by_cases hz : A.rank = 0
      · rw [hz, Nat.cast_zero, Real.logb_zero]
        positivity
      have hpos : 0 < (A.rank : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hpos).mpr hrank
    have hb := hP.split A ha L u 0 (W-u)
    rw [add_zero, add_sub_cancel] at hb
    have upper := hP.upper A ha L u hL.le hu
    rw [hlog] at upper
    exact hb.trans (add_le_add upper ((hP.rank A ha _ hw).trans
      (mul_le_mul_of_nonneg_left hr hw)))
  · intro v hv hv'
    have hl := sub_nonneg.mpr hv'
    by_cases he : E = 0
    · simp only [extendPrice, ite_eq_left he]
      positivity
    rw [extendPrice, ite_eq_right he]
    have hs : Real.logb 2 (nnz E : ℝ) ≤ m*(1+q) := by
      rw [show nnz E = edits H A from nnz_sub H A]
      by_cases hz : edits H A = 0
      · rw [hz, Nat.cast_zero, Real.logb_zero]
        positivity
      have hpos : 0 < (edits H A : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hpos).mpr hedits
    have hb := hP.split E he v W (L-v) 0
    rw [add_zero, add_sub_cancel] at hb
    have upper := hP.upper E he v W hv hW.le
    rw [hlog] at upper
    have hs' := (hP.support E he _ hl).trans (mul_le_mul_of_nonneg_left hs hl)
    linarith only [hb, upper, hs']

#print axioms matrix_price_bounds

theorem rank_sum_le (A B : Matrix ι ι K) :
    (A + B).rank ≤ A.rank + B.rank := by
  simp only [Matrix.rank]
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro y ⟨x, rfl⟩
  refine Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, ?_⟩
  exact congrArg (fun f : (ι → K) →ₗ[K] (ι → K) => f x) (Matrix.mulVecLin_add A B).symm

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def bitIP (n : ℕ) (K : Type) [Field K] : Matrix (Bits n) (Bits n) K :=
  Matrix.of fun x y => if (∑ i, x i * y i) = 0 then 0 else 1

def walsh (n : ℕ) (K : Type) [Field K] : Matrix (Bits n) (Bits n) K :=
  Matrix.of fun x y => if (∑ i, x i * y i) = 0 then 1 else -1


end
end RectangleRigidity
