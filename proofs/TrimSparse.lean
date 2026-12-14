import MatrixRigidity

/-! Restore all errors on heavy rows or columns without double-counting their intersection. -/
namespace RectangleRigidity
noncomputable section
open Finset
open scoped Classical

variable {ι K : Type} [Fintype ι] [Field K] {D s : ℝ}

private theorem heavy_count (f : ι → ℕ) (hD : 0 < D)
    (hs : ((∑ i, f i : ℕ) : ℝ) ≤ s) :
    ((univ.filter fun i => ⌊D⌋₊ < f i).card : ℝ) ≤ s / D := by
  let S := univ.filter fun i => ⌊D⌋₊ < f i
  rw [le_div_iff₀ hD]
  calc
    _ = ∑ _i ∈ S, D := by simp [S]
    _ ≤ ∑ i ∈ S, (f i : ℝ) := by
      exact sum_le_sum fun _ hi => ((Nat.floor_lt hD.le).mp (mem_filter.mp hi).2).le
    _ ≤ ∑ i, (f i : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ ≤ s := by simpa only [Nat.cast_sum] using hs

/-- Cap each row and column of the residual at floor D entries.
    The approximant pays at most one rank for each restored row or column. -/
theorem trim_sparse (H A₀ : Matrix ι ι K) (hD : 0 < D) (hs : (edits H A₀ : ℝ) ≤ s) :
    ∃ A : Matrix ι ι K, (A.rank : ℝ) ≤ (A₀.rank : ℝ) + 2*s/D ∧
      (edits H A : ℝ) ≤ s ∧
      (∀ j, (univ.filter fun i => (H-A) i j ≠ 0).card ≤ ⌊D⌋₊) ∧
      ∀ i, (univ.filter fun j => (H-A) i j ≠ 0).card ≤ ⌊D⌋₊ := by
  let r := fun i => (univ.filter fun j => H i j ≠ A₀ i j).card
  let c := fun j => (univ.filter fun i => H i j ≠ A₀ i j).card
  let R := univ.filter fun i => ⌊D⌋₊ < r i
  let C := univ.filter fun j => ⌊D⌋₊ < c j
  have hR : (R.card : ℝ) ≤ s/D := heavy_count r hD hs
  have hC : (C.card : ℝ) ≤ s/D := by
    apply heavy_count c hD
    have eq : ∑ j, c j = edits H A₀ := by
      simp only [c, edits, card_filter]
      rw [sum_comm]
    rwa [eq]
  let U : Matrix ι ι K := Matrix.of fun i j => if i ∈ R then H i j - A₀ i j else 0
  let V : Matrix ι ι K := Matrix.of fun i j => if i ∉ R ∧ j ∈ C then H i j - A₀ i j else 0
  let A := A₀ + U + V
  have hu : U.rank ≤ R.card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    change i ∉ R at hi
    funext j
    simp [U, Matrix.row, hi]
  have hv : V.rank ≤ C.card := by
    rw [← Matrix.rank_transpose]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro j hj
    change j ∉ C at hj
    funext i
    simp [V, Matrix.row, hj]
  have rem (i j : ι) (h : H i j ≠ A i j) : i ∉ R ∧ j ∉ C ∧ H i j ≠ A₀ i j := by
    by_cases hi : i ∈ R
    · simp [A, U, V, hi] at h
    by_cases hj : j ∈ C
    · simp [A, U, V, hi, hj] at h
    exact ⟨hi, hj, by simpa [A, U, V, hi, hj] using h⟩
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · have hr : A.rank ≤ A₀.rank + R.card + C.card :=
      (rank_sum_le _ _).trans (Nat.add_le_add ((rank_sum_le _ _).trans
        (Nat.add_le_add_left hu _)) hv)
    refine (Nat.cast_le.mpr hr).trans ?_
    push_cast
    rw [mul_div_assoc]
    linarith
  · refine le_trans (Nat.cast_le.mpr ?_) hs
    exact sum_le_sum fun i _ => card_le_card fun j hj =>
      mem_filter.mpr ⟨mem_univ _, (rem i j (mem_filter.mp hj).2).2.2⟩
  · intro j
    by_cases hj : j ∈ C
    · have hzero (i : ι) : H i j = A i j :=
        by_contra fun h => (rem i j h).2.1 hj
      simp [Matrix.sub_apply, hzero]
    refine le_trans (b := c j) (card_le_card ?_) (le_of_not_gt fun h =>
      hj (mem_filter.mpr ⟨mem_univ _, h⟩))
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (rem i j (sub_ne_zero.mp (mem_filter.mp hi).2)).2.2⟩
  · intro i
    by_cases hi : i ∈ R
    · have hzero (j : ι) : H i j = A i j :=
        by_contra fun h => (rem i j h).1 hi
      simp [Matrix.sub_apply, hzero]
    refine le_trans (b := r i) (card_le_card ?_) (le_of_not_gt fun h =>
      hi (mem_filter.mpr ⟨mem_univ _, h⟩))
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (rem i j (sub_ne_zero.mp (mem_filter.mp hj).2)).2.2⟩

#print axioms trim_sparse
end
end RectangleRigidity
