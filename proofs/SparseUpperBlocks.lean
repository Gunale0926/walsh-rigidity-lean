import MatrixRigidity

namespace RectangleRigidity

/-- The uniform-bit specialization of the sparse parity lemma needed in Theorem 1.6. -/
def SparseParityUniform (C₀ : ℝ) : Prop :=
  ∀ (k : ℕ) (d : ℝ), 2 ≤ d → d < k →
    ∃ (s : Finset (Finset (Fin k))) (c : Finset (Fin k) → ZMod 3),
      (s.card : ℝ) ≤ (2 : ℝ) ^ (C₀ * Real.sqrt (k * d)) ∧
      (∀ S ∈ s, (S.card : ℝ) ≤ C₀ * Real.sqrt (k * d)) ∧
      ((Finset.univ.filter fun z : Fin k → Bool =>
        (∑ S ∈ s, c S * ∏ i ∈ S, if z i then (1 : ZMod 3) else 0) ≠
        ∏ i, if z i then (-1 : ZMod 3) else 1).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) - d)

end RectangleRigidity

/-!
Pair the coordinates. Over the field of three elements the two matrices
I − H₂ and I + H₂ are twice the spectral projections. Their difference is
H₂ and their sum is 2I. A rank-two factorization for each is enough here.
-/
namespace RectangleRigidity.SparseUpper
noncomputable section
open Finset

variable {n k l : ℕ}

abbrev Pair := ZMod 2 × ZMod 2
abbrev Pairing (n k l : ℕ) := ((Fin k × Fin 2) ⊕ Fin l) ≃ Fin n

def block (e : Pairing n k l) (x : Bits n) (i : Fin k) : Pair :=
  (x (e (.inl (i, 0))), x (e (.inl (i, 1))))

def tail (e : Pairing n k l) (x : Bits n) : Bits l :=
  fun j => x (e (.inr j))

private def sign (t : ZMod 2) : ZMod 3 := if t = 0 then 1 else -1

private theorem sign_sum {ι : Type} (s : Finset ι) (t : ι → ZMod 2) :
    sign (∑ i ∈ s, t i) = ∏ i ∈ s, sign (t i) := by
  classical
  have h : ∀ a b : ZMod 2, sign (a+b) = sign a * sign b := by decide
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, h, ih]

def q (b : Bool) (x y : Pair) : ZMod 3 :=
  (if x = y then 1 else 0) +
    (if b then 1 else -1) * sign (x.1*y.1 + x.2*y.2)

private def u (b : Bool) (x : Pair) (a : Bool) : ZMod 3 :=
  if x.1 = 0 then
    if a then (if x.2 = 0 then 0 else 1) else (if x.2 = 0 then 1 else 0)
  else if b then
    if x.2 = 0 then (if a then -1 else 1) else (if a then 0 else -1)
  else if a then 1 else (if x.2 = 0 then 0 else 1)

private def v (b a : Bool) (y : Pair) : ZMod 3 :=
  q b (0, if a then 1 else 0) y

private theorem factor (b : Bool) (x y : Pair) :
    q b x y = ∑ a : Bool, u b x a * v b a y := by
  rw [Fintype.sum_bool]
  revert b x y
  decide

private theorem sign_block (x y : Pair) :
    (∑ b : Bool, (if b then (-1 : ZMod 3) else 1) * q b x y) =
      sign (x.1*y.1 + x.2*y.2) := by
  rw [Fintype.sum_bool]
  revert x y
  decide

theorem off_diagonal (x y : Pair) (h : x ≠ y) :
    (∑ b : Bool, q b x y) = 0 := by
  simp [q, h]

/-- Apply weights to the tensor factors indexed by the signs, with the
    remaining unpaired coordinates carrying their original Walsh matrix. -/
def mix (e : Pairing n k l) (f : (Fin k → Bool) → ZMod 3) :
    Matrix (Bits n) (Bits n) (ZMod 3) :=
  Matrix.of fun x y =>
    ∑ z, f z * ((∏ i, q (z i) (block e x i) (block e y i)) *
      walsh l (ZMod 3) (tail e x) (tail e y))

theorem mix_product (e : Pairing n k l) (w : Fin k → Bool → ZMod 3) (x y : Bits n) :
    mix e (fun z => ∏ i, w i (z i)) x y =
      (∏ i, ∑ b, w i b * q b (block e x i) (block e y i)) *
        walsh l (ZMod 3) (tail e x) (tail e y) := by
  rw [Fintype.prod_sum, sum_mul]
  simp only [mix, Matrix.of_apply, prod_mul_distrib, mul_assoc]

theorem mix_parity (e : Pairing n k l) :
    mix e (fun z => ∏ i, if z i then (-1 : ZMod 3) else 1) = walsh n (ZMod 3) := by
  ext x y
  rw [mix_product e (fun _ b => if b then -1 else 1)]
  simp only [sign_block]
  change _ * sign (∑ j, tail e x j * tail e y j) = sign (∑ i, x i * y i)
  rw [← e.sum_comp (fun i => x i * y i), Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, block, tail,
    show ∀ a b : ZMod 2, sign (a+b) = sign a * sign b by decide, sign_sum]

/-- The weighted sum over exceptional sign patterns factors through
    one copy of the two-dimensional space per pair, times the tail space. -/
theorem mix_rank (e : Pairing n k l) (f : (Fin k → Bool) → ZMod 3)
    (Z : Finset (Fin k → Bool)) (hf : ∀ z ∉ Z, f z = 0) :
    (mix e f).rank ≤ Z.card * (2^k * 2^l) := by
  let L : Matrix (Bits n) (Z × ((Fin k → Bool) × Bits l)) (ZMod 3) :=
    Matrix.of fun x t =>
      if tail e x = t.2.2 then
        f t.1 * ∏ i, u (t.1.val i) (block e x i) (t.2.1 i)
      else 0
  let R : Matrix (Z × ((Fin k → Bool) × Bits l)) (Bits n) (ZMod 3) :=
    Matrix.of fun t y =>
      (∏ i, v (t.1.val i) (t.2.1 i) (block e y i)) *
        walsh l (ZMod 3) t.2.2 (tail e y)
  have eq : mix e f = L * R := by
    ext x y
    rw [mix, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [← sum_subset (subset_univ Z) (fun z _ hz => by rw [hf z hz, zero_mul])]
    rw [← Finset.sum_coe_sort]
    apply sum_congr rfl
    intro z _
    rw [Fintype.sum_prod_type]
    simp only [L, R, Matrix.of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ,
      ite_true, factor, Fintype.prod_sum, prod_mul_distrib, sum_mul, mul_sum, mul_assoc]
  rw [eq]
  refine (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans ?_)
  simp [Bits, ZMod.card]

#print axioms mix_parity
#print axioms mix_rank

end
end RectangleRigidity.SparseUpper
