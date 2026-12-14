import MatrixRigidity
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RingTheory.Flat.Basic

/-!
Theorem 1.3, upper bound. The signed swap on the first bit anticommutes
with the Walsh matrix, so the two eigenspaces have the same dimension.
For positive even n, subtract 2^(n/2) I. For odd n ≥ 3, tensor the
resulting approximation with the two-by-two Walsh matrix.
-/
namespace RectangleRigidity
noncomputable section
open scoped Classical Kronecker

variable {K : Type} [Field K] {n : ℕ}

private def bitSign (K : Type) [Field K] (x : ZMod 2) : K :=
  if x = 0 then 1 else -1

private def twoWalsh (K : Type) [Field K] : Matrix (ZMod 2) (ZMod 2) K :=
  Matrix.of fun x y => bitSign K (x*y)

private theorem bitSign_add (K : Type) [Field K] (x y : ZMod 2) :
    bitSign K (x+y) = bitSign K x * bitSign K y := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    simp [bitSign, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem twoWalsh_square (K : Type) [Field K] :
    twoWalsh K * twoWalsh K = (2 : K) • 1 := by
  ext x y
  rw [Matrix.mul_apply]
  change (∑ z : Fin 2, twoWalsh K x z * twoWalsh K z y) = _
  rw [Fin.sum_univ_two]
  change twoWalsh K x 0 * twoWalsh K 0 y + twoWalsh K x 1 * twoWalsh K 1 y = _
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    norm_num [twoWalsh, bitSign, Matrix.of_apply]

private def headTail (n : ℕ) : Bits (n+1) ≃ ZMod 2 × Bits n :=
  (Fin.consEquiv fun _ : Fin (n+1) => ZMod 2).symm

private def addBit (A : Matrix (Bits n) (Bits n) K) : Matrix (Bits (n+1)) (Bits (n+1)) K :=
  (twoWalsh K ⊗ₖ A).submatrix (headTail n) (headTail n)

private theorem walsh_succ (n : ℕ) (K : Type) [Field K] :
    walsh (n+1) K = addBit (walsh n K) := by
  ext x y
  change bitSign K (∑ i, x i * y i) =
    bitSign K (x 0 * y 0) * bitSign K (∑ i : Fin n, x i.succ * y i.succ)
  rw [Fin.sum_univ_succ, bitSign_add]

/-- Orthogonality by induction on the coordinates, valid in every field. -/
theorem walsh_square (n : ℕ) (K : Type) [Field K] :
    walsh n K * walsh n K = (2 : K)^n • 1 := by
  induction n with
  | zero =>
    ext x y
    simp [Matrix.mul_apply, walsh, Subsingleton.elim x y]
  | succ n ih =>
    rw [walsh_succ, addBit, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ih, twoWalsh_square, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul, ← pow_succ', Matrix.submatrix_smul,
      Pi.smul_apply, Pi.smul_apply, Matrix.submatrix_one_equiv]

private def turn (K : Type) [Field K] : Matrix (ZMod 2) (ZMod 2) K :=
  Matrix.of fun x y => if x = y then 0 else bitSign K x

private theorem turn_laws (K : Type) [Field K] :
    turn K * turn K = (-1:K) • 1 ∧
      twoWalsh K * turn K = (-1:K) • (turn K * twoWalsh K) := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hsum (f : ZMod 2 → K) : ∑ z, f z = f 0 + f 1 := by
    let g : Fin 2 → K := f
    exact Fin.sum_univ_two g
  constructor <;> ext x y <;> rw [Matrix.mul_apply, hsum] <;>
    rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    norm_num [turn, twoWalsh, bitSign, Matrix.mul_apply, hsum]

/-- The signed swap J on the first bit has inverse -J and anticommutes with H. -/
private theorem signed_swap (K : Type) [Field K] (hn : 0 < n) :
    ∃ J : Matrix (Bits n) (Bits n) K,
      J * J = -1 ∧ walsh n K * J = -(J * walsh n K) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let I : Matrix (Bits m) (Bits m) K := 1
  obtain ⟨hs, ha⟩ := turn_laws K
  refine ⟨(turn K ⊗ₖ I).submatrix (headTail m) (headTail m),?_,?_⟩
  · unfold I
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hs, one_mul,
      Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.submatrix_smul,
      Pi.smul_apply, Pi.smul_apply, Matrix.submatrix_one_equiv, neg_one_smul]
  · unfold I
    rw [walsh_succ, addBit, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ha, mul_one, one_mul,
      Matrix.smul_kronecker, Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply,
      neg_one_smul]

open Module Module.End

/-- J sends each eigenspace injectively into the opposite one. -/
private theorem eigen_dim_le (H J : Matrix (Bits n) (Bits n) K) (c : K)
    (hs : J * J = -1) (ha : H * J = -(J * H)) :
    finrank K (eigenspace H.mulVecLin c) ≤ finrank K (eigenspace H.mulVecLin (-c)) := by
  have hmem (v : eigenspace H.mulVecLin c) :
      J.mulVecLin v.val ∈ eigenspace H.mulVecLin (-c) := by
    have hv : H.mulVec v.val = c • v.val := mem_eigenspace_iff.mp v.property
    rw [mem_eigenspace_iff, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, ha, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_smul, neg_smul]
  let f := (J.mulVecLin.domRestrict (eigenspace H.mulVecLin c)).codRestrict
    (eigenspace H.mulVecLin (-c)) hmem
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  intro v w h
  have h' : J.mulVec v.val = J.mulVec w.val := congrArg Subtype.val h
  have hh := congrArg J.mulVec h'
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hs, Matrix.neg_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, neg_inj] at hh
  exact Subtype.ext hh

private theorem eigen_rank_sum (H : Matrix (Bits n) (Bits n) K) (c : K) :
    (H - c • 1).rank + finrank K (eigenspace H.mulVecLin c) = 2^n := by
  have hk : LinearMap.ker (H - c • 1).mulVecLin = eigenspace H.mulVecLin c := by
    ext v
    rw [LinearMap.mem_ker, mem_eigenspace_iff, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
  rw [Matrix.rank, ← hk, LinearMap.finrank_range_add_finrank_ker, finrank_pi]
  simp [Bits, ZMod.card]

/-- The opposite eigenspaces are equidimensional in any positive dimension. -/
theorem walsh_opposite_eigenspaces (hn : 0 < n) (c : K) :
    finrank K (eigenspace (walsh n K).mulVecLin c) =
      finrank K (eigenspace (walsh n K).mulVecLin (-c)) := by
  obtain ⟨J, hs, ha⟩ := signed_swap K hn
  apply le_antisymm (eigen_dim_le _ J c hs ha)
  let d := fun a : K => finrank K (eigenspace (walsh n K).mulVecLin a)
  have h : d (-c) ≤ d (- -c) := eigen_dim_le _ J (-c) hs ha
  rw [neg_neg] at h
  exact h

/-- For even positive n, subtract the specific diagonal 2^(n/2) I.
    The two distinct eigenvalues give rank exactly half outside characteristic two. -/
theorem walsh_diagonal_rank (K : Type) [Field K] (hn : 0 < n) (he : Even n) :
    (walsh n K - (2:K)^(n/2) • 1).rank ≤ 2^n / 2 ∧
      (ringChar K ≠ 2 → (walsh n K - (2:K)^(n/2) • 1).rank = 2^n / 2) := by
  let H := walsh n K
  let c := (2:K)^(n/2)
  let A := H - c • 1
  let B := H - (-c) • 1
  have eq : A.rank = B.rank := by
    have a := eigen_rank_sum H c
    have b := eigen_rank_sum H (-c)
    have e := walsh_opposite_eigenspaces hn c
    change A.rank + _ = _ at a
    change B.rank + _ = _ at b
    unfold H at a b
    omega
  have prod : A * B = 0 := by
    have hpow : (2:K)^n = c*c := by
      unfold c
      rw [← pow_add, show n/2 + n/2 = n by obtain ⟨d,hd⟩ := he; omega]
    unfold A B H
    rw [neg_smul, sub_neg_eq_add, sub_mul, mul_add, mul_add, walsh_square, hpow,
       Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
       mul_one, one_mul, one_mul, smul_smul]
    abel
  have h₁ := Matrix.rank_add_rank_le_card_of_mul_eq_zero prod
  have hc : Fintype.card (Bits n) = 2^n := by simp [Bits, ZMod.card]
  rw [hc] at h₁
  change A.rank ≤ _ ∧ (_ → A.rank = _)
  refine ⟨by omega, fun hK => ?_⟩
  have h₂ : (2:K) ≠ 0 := Ring.two_ne_zero hK
  have hfull := Matrix.rank_mul_le_left H H
  unfold H at hfull
  rw [walsh_square, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ h₂)), Matrix.rank_one, hc] at hfull
  have hsum : A + B = (2:K) • H := by
    unfold A B
    rw [neg_smul, sub_neg_eq_add, two_smul K H]
    abel
  have h₃ := rank_sum_le A B
  rw [hsum, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero h₂)] at h₃
  unfold H at h₃
  omega

/-- Tensoring with H₁. We specialize rank multiplicativity to this product,
    using tensor-product bases as in OAI.LinearAlgebra.SpectralBooks.KroneckerRank. -/
private theorem addBit_rank (A : Matrix (Bits n) (Bits n) K) :
    (addBit A).rank = (twoWalsh K).rank * A.rank := by
  let e := Pi.basisFun K (ZMod 2)
  let f := Pi.basisFun K (Bits n)
  let g := e.tensorProduct f
  rw [addBit, Matrix.rank_submatrix, Matrix.rank_eq_finrank_range_toLin _ g g,
    Matrix.rank_eq_finrank_range_toLin _ e e, Matrix.rank_eq_finrank_range_toLin _ f f]
  unfold g
  rw [Matrix.toLin_kronecker, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

private theorem addBit_edits (A : Matrix (Bits n) (Bits n) K) :
    edits (walsh (n+1) K) (addBit A) = 4 * edits (walsh n K) A := by
  let e := (headTail n).symm
  have eq (a b : ZMod 2) (x y : Bits n) :
      (walsh (n+1) K (e (a,x)) (e (b,y)) ≠ addBit A (e (a,x)) (e (b,y))) ↔
        (walsh n K x y ≠ A x y) := by
    have nz : twoWalsh K a b ≠ 0 := by
      change bitSign K (a*b) ≠ 0
      unfold bitSign
      split <;> simp
    rw [walsh_succ]
    simp only [addBit, e, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]
    exact not_congr (mul_right_inj' nz)
  have total : edits (walsh (n+1) K) (addBit A) =
      ∑ _a : ZMod 2, ∑ _b : ZMod 2, edits (walsh n K) A := by
    simp only [edits, Finset.card_filter]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod 2)))]
    apply Finset.sum_congr rfl
    intro x _
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [eq]
  simp only [total, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
    ← mul_assoc, show (2:ℕ)*2 = 4 by rfl]

private theorem even_upper (hK : ringChar K ≠ 2) (hn : 0 < n) (he : Even n) :
    ∃ A : Matrix (Bits n) (Bits n) K, A.rank = 2^n / 2 ∧ edits (walsh n K) A = 2^n := by
  refine ⟨_,(walsh_diagonal_rank K hn he).2 hK,?_⟩
  rw [← nnz_sub, sub_sub_cancel]
  have h : (2:K)^(n/2) ≠ 0 := pow_ne_zero _ (Ring.two_ne_zero hK)
  simp [nnz, Matrix.one_apply, h, Finset.card_filter, Bits, ZMod.card]

/-- The paper's construction in its stated range. Rank and edit counts are exact. -/
theorem walsh_half_exact (hK : ringChar K ≠ 2) (hn : 2 ≤ n) :
    ∃ A : Matrix (Bits n) (Bits n) K, A.rank = 2^n / 2 ∧
      edits (walsh n K) A = if Even n then 2^n else 2 * 2^n := by
  by_cases he : Even n
  · rw [ite_eq_left he]
    exact even_upper hK (by omega) he
  · rw [ite_eq_right he]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm : Even m := by rw [Nat.even_add_one, not_not] at he; exact he
    obtain ⟨A,hr,hs⟩ := even_upper hK (by omega : 0 < m) hm
    have ht := Matrix.rank_mul_le_left (twoWalsh K) (twoWalsh K)
    rw [twoWalsh_square, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (Ring.two_ne_zero hK)), Matrix.rank_one, ZMod.card] at ht
    have h₂ : (twoWalsh K).rank = 2 :=
      le_antisymm ((twoWalsh K).rank_le_card_height.trans_eq (ZMod.card _)) ht
    refine ⟨addBit A,?_,?_⟩
    · rw [addBit_rank, h₂, hr, pow_succ]
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [pow_succ]
      omega
    · rw [addBit_edits, hs, pow_succ]
      omega

/-- The same bounds extend to tiny dimensions and to characteristic two. -/
theorem walsh_half_upper (n : ℕ) (K : Type) [Field K] :
    ∃ A : Matrix (Bits n) (Bits n) K, A.rank ≤ 2^n / 2 ∧
      edits (walsh n K) A ≤ if Even n then 2^n else 2 * 2^n := by
  by_cases hn : 2 ≤ n
  · by_cases hK : ringChar K ≠ 2
    · obtain ⟨A,hr,hs⟩ := walsh_half_exact hK hn
      exact ⟨A,hr.le,hs.le⟩
    · have h₂ : (2:K) = 0 := by
        have h : (ringChar K : K) = 0 := ringChar.Nat.cast_ringChar
        rw [not_ne_iff.mp hK] at h
        simpa using h
      have hz := walsh_square n K
      rw [h₂, zero_pow (by omega : n ≠ 0), zero_smul] at hz
      have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
      rw [show Fintype.card (Bits n) = 2^n by simp [Bits, ZMod.card]] at hr
      exact ⟨walsh n K,by omega,by simp [edits]⟩
  · refine ⟨0,by simp,?_⟩
    have h : edits (walsh n K) 0 ≤ ∑ _x : Bits n, Fintype.card (Bits n) :=
      Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
    refine h.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Bits, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> norm_num

#print axioms walsh_square
#print axioms walsh_opposite_eigenspaces
#print axioms walsh_diagonal_rank
#print axioms walsh_half_exact
#print axioms walsh_half_upper
end
end RectangleRigidity
