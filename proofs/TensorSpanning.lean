import TensorWalsh
import TensorGreedy

/-! Cover by translates of a product of kernels, then select sparse columns. -/
namespace RectangleRigidity.TensorCover
open Matrix Module PauliLift WalshSym
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {n D : ℕ}

private theorem kernel_projection (A : Square n K) :
    ∃ B : Square n K, LinearMap.range B.mulVecLin = LinearMap.ker A.mulVecLin := by
  obtain ⟨W,h⟩ := (LinearMap.ker A.mulVecLin).exists_isCompl
  refine ⟨LinearMap.toMatrix' ((LinearMap.ker A.mulVecLin).projection W h),?_⟩
  rw [← Matrix.toLin'_apply',Matrix.toLin'_toMatrix',Submodule.range_projection]

private theorem step (A B : Square n K)
    (hB : LinearMap.range B.mulVecLin = LinearMap.ker A.mulVecLin)
    (hD : ∀ j, weight ((walsh n K - A).col j) ≤ D) (i : Bits n × Bits n) :
    ∃ J : Square n K, J * B = (A * action K i) * B ∧ J.rank ≤ 2*A.rank ∧
      ∀ j, weight (J.col j) ≤ 2*D := by
  obtain ⟨L,hL,hw⟩ := sparse_step A hD i
  let J := LinearMap.toMatrix' L
  have hJ : J.mulVecLin = L := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  refine ⟨J,?_,?_,hw⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply',Matrix.toLin'_apply',Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,
      Matrix.mulVecLin_mul,hJ,action_apply]
    apply LinearMap.ext
    intro v
    exact hL _ (by rw [← hB]; exact ⟨v,rfl⟩)
  · rw [Matrix.rank, hJ]
    apply PauliLift.rank_bound
    rintro _ ⟨v,rfl⟩
    exact ⟨shiftSign K i v,(hL _ v.property).symm⟩

/-- On a product of kernels, the product of the sparse differences
    agrees with the translated tensor power, with a separate shift in each factor. -/
private theorem step_power (A B : Square n K)
    (hB : LinearMap.range B.mulVecLin = LinearMap.ker A.mulVecLin)
    (hD : ∀ j, weight ((walsh n K - A).col j) ≤ D)
    (p : ℕ) (i : Bits (width n p) × Bits (width n p)) :
    ∃ J : Square (width n p) K, J * power B p = (power A p * action K i) * power B p ∧
      J.rank ≤ (2*A.rank)^(p+1) ∧ ∀ j, weight (J.col j) ≤ (2*D)^(p+1) := by
  induction p with
  | zero =>
    rw [pow_one,pow_one]
    exact step A B hB hD i
  | succ p ih =>
    change Bits (width n p + n) × Bits (width n p + n) at i
    let e := split (width n p) n
    obtain ⟨X,hX,hXr,hXw⟩ := ih ((e i.1).1,(e i.2).1)
    obtain ⟨Y,hY,hYr,hYw⟩ := step A B hB hD ((e i.1).2,(e i.2).2)
    refine ⟨join X Y,?_,?_,?_⟩
    · change join X Y * join (power B p) B =
        (join (power A p) A * action K (n:=width n p+n) i) * join (power B p) B
      rw [split_action (m:=width n p) (n:=n) i, ← join_mul, ← join_mul, ← join_mul, hX, hY]
    · rw [pow_succ _ (p+1)]
      exact (join_rank X Y).le.trans (Nat.mul_le_mul hXr hYr)
    · rw [pow_succ _ (p+1)]
      exact join_weight hXw hYw

theorem tensor_columns (hK : ringChar K ≠ 2) (A : Square n K)
    (hD : ∀ j, weight ((walsh n K - A).col j) ≤ D) {p l : ℕ}
    (hc : ((2:ℝ)^n)^(p+1) *
      (1-(((2:ℝ)^n - A.rank)/(2:ℝ)^n)^(p+1))^l < 1) :
    ∃ (X : Matrix (Bits (width n p)) (Fin (l*(2*A.rank)^(p+1))) K)
      (C : Matrix (Fin (l*(2*A.rank)^(p+1))) (Bits (width n p)) K),
      power A p = X * C ∧ ∀ j, weight (X.col j) ≤ (2*D)^(p+1) := by
  obtain ⟨B,hB⟩ := kernel_projection A
  let U := LinearMap.range (power B p).mulVecLin
  apply greedy_sparse (shiftSign K) (irreducible hK _) U (permutes U)
  · intro i
    obtain ⟨J,hJ,hr,hw⟩ := step_power A B hB hD p i
    refine ⟨J,?_,hr,hw⟩
    rintro _ ⟨v,rfl⟩
    have h := congrArg (fun T => Matrix.mulVecLin T v) hJ
    simp only [Matrix.mulVecLin_mul,LinearMap.comp_apply,action_apply] at h
    exact h
  · have hf := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, ← hB,show Fintype.card (Bits n) = 2^n by simp [Bits,ZMod.card]] at hf
    have hb : (B.rank:ℝ) = (2:ℝ)^n - A.rank := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact_mod_cast hf
    have hu : (finrank K U:ℝ) = ((2:ℝ)^n-A.rank)^(p+1) := by
      change ((power B p).rank:ℝ) = _
      rw [power_rank,Nat.cast_pow,hb]
    have hn : (Fintype.card (Bits (width n p)):ℝ) = ((2:ℝ)^n)^(p+1) := by
      simp [Bits,ZMod.card,width_eq,pow_mul]
    rw [hu, hn, ← div_pow]
    exact hc

#print axioms tensor_columns
end
end RectangleRigidity.TensorCover
