import SparseUpperBlocks

/-! A monomial indexed by S leaves every pair outside S unchanged. -/
namespace RectangleRigidity.SparseUpper
noncomputable section
open Finset
variable {n k l : ℕ}

private def monomial (S : Finset (Fin k)) (z : Fin k → Bool) : ZMod 3 :=
  ∏ i ∈ S, if z i then 1 else 0

private theorem monomial_support (e : Pairing n k l) (S : Finset (Fin k)) (x y : Bits n)
    (h : mix e (monomial S) x y ≠ 0) : ∀ i ∉ S, block e x i = block e y i := by
  intro i hi
  by_contra hne
  let w : Fin k → Bool → ZMod 3 := fun j b => if j ∈ S then (if b then 1 else 0) else 1
  have eq : monomial S = fun z => ∏ j, w j (z j) := by
    funext z
    simp [monomial, w]
  apply h
  rw [eq, mix_product]
  have zero : (∑ b, w i b * q b (block e x i) (block e y i)) = 0 := by
    simpa only [w, ite_eq_right hi, one_mul] using off_diagonal _ _ hne
  rw [prod_eq_zero (mem_univ i) zero, zero_mul]

private def neighborhood (e : Pairing n k l) (x : Bits n) (S : Finset (Fin k)) :
    Finset (Bits n) :=
  univ.filter fun y => ∀ i ∉ S, block e x i = block e y i

private theorem neighborhood_size (e : Pairing n k l) (x : Bits n) (S : Finset (Fin k)) :
    (neighborhood e x S).card ≤ 4^S.card * 2^l := by
  let keep : Bits n → (S → Pair) × Bits l :=
    fun y => (fun i => block e y i, tail e y)
  have inj : Set.InjOn keep (neighborhood e x S) := by
    intro y hy z hz h
    have bs : ∀ i, block e y i = block e z i := by
      intro i
      by_cases hi : i ∈ S
      · exact congrFun (congrArg Prod.fst h) ⟨i, hi⟩
      · exact ((mem_filter.mp hy).2 i hi).symm.trans ((mem_filter.mp hz).2 i hi)
    funext j
    obtain ⟨p, rfl⟩ := e.surjective j
    rcases p with ⟨i,a⟩ | j
    · fin_cases a
      · exact congrArg Prod.fst (bs i)
      · exact congrArg Prod.snd (bs i)
    · exact congrFun (congrArg Prod.snd h) j
  refine (card_le_card_of_injOn keep (t := univ) (fun _ _ => mem_univ _) inj).trans ?_
  simp [Pair, Bits, ZMod.card]

private theorem polynomial_support (e : Pairing n k l) (s : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → ZMod 3) (x y : Bits n)
    (h : mix e (fun z => ∑ S ∈ s, c S * monomial S z) x y ≠ 0) :
    y ∈ s.biUnion (neighborhood e x) ∧ x ∈ s.biUnion (neighborhood e y) := by
  have eq : mix e (fun z => ∑ S ∈ s, c S * monomial S z) x y =
      ∑ S ∈ s, c S * mix e (monomial S) x y := by
    simp only [mix, Matrix.of_apply, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  rw [eq] at h
  obtain ⟨S, hS, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hm := monomial_support e S x y (right_ne_zero_of_mul hne)
  exact ⟨mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨mem_univ _, hm⟩⟩,
    mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨mem_univ _, fun i hi => (hm i hi).symm⟩⟩⟩

/-- A deterministic transformation valid for every sparse ternary polynomial.
    Its error count on signs bounds the rank. Its monomial support controls
    both row and column edits, independently of the coefficients. -/
theorem walsh_of_polynomial (hn : n = 2*k + l) (s : Finset (Finset (Fin k)))
    (c : Finset (Fin k) → ZMod 3) :
    ∃ A : Matrix (Bits n) (Bits n) (ZMod 3),
      A.rank ≤ (univ.filter fun z : Fin k → Bool =>
          (∑ S ∈ s, c S * ∏ i ∈ S, if z i then (1 : ZMod 3) else 0) ≠
          ∏ i, if z i then (-1 : ZMod 3) else 1).card * (2^k * 2^l) ∧
      (∀ x, (univ.filter fun y => walsh n (ZMod 3) x y ≠ A x y).card ≤
        ∑ S ∈ s, 4^S.card * 2^l) ∧
      (∀ y, (univ.filter fun x => walsh n (ZMod 3) x y ≠ A x y).card ≤
        ∑ S ∈ s, 4^S.card * 2^l) := by
  let e : Pairing n k l := Fintype.equivOfCardEq (by simp [hn, Nat.mul_comm])
  let p : (Fin k → Bool) → ZMod 3 := fun z => ∏ i, if z i then -1 else 1
  let g : (Fin k → Bool) → ZMod 3 := fun z => ∑ S ∈ s, c S * monomial S z
  let A := mix e (fun z => p z - g z)
  have sub : walsh n (ZMod 3) - A = mix e g := by
    rw [← mix_parity e]
    ext x y
    simp only [A, p, mix, Matrix.sub_apply, Matrix.of_apply, sub_mul,
      sum_sub_distrib, sub_sub_cancel]
  have hxy (x y : Bits n) (h : walsh n (ZMod 3) x y ≠ A x y) :
      y ∈ s.biUnion (neighborhood e x) ∧ x ∈ s.biUnion (neighborhood e y) := by
    apply polynomial_support e s c
    change mix e g x y ≠ 0
    rw [← sub, Matrix.sub_apply]
    exact sub_ne_zero.mpr h
  have size (x : Bits n) : (s.biUnion (neighborhood e x)).card ≤ ∑ S ∈ s, 4^S.card * 2^l :=
    card_biUnion_le.trans (sum_le_sum fun S _ => neighborhood_size e x S)
  refine ⟨A, mix_rank e _ _ ?_, ?_, ?_⟩
  · intro z hz
    apply sub_eq_zero.mpr
    exact Eq.symm (not_ne_iff.mp fun h => hz (mem_filter.mpr ⟨mem_univ _, h⟩))
  · intro x
    exact le_trans (card_le_card fun y hy => (hxy x y (mem_filter.mp hy).2).1) (size x)
  · intro y
    exact le_trans (card_le_card fun x hx => (hxy x y (mem_filter.mp hx).2).2) (size y)

#print axioms walsh_of_polynomial
end
end RectangleRigidity.SparseUpper
