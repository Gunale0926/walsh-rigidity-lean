import FormulaRank

/-! Zero filling, corrected Walsh translates, and a single sign majority. -/
namespace RectangleRigidity.ErrorLower
open Formula
noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}
abbrev Pair (n : ℕ) := Bits n × Bits n
abbrev Votes (n k : ℕ) := Fin k → Pair n
abbrev Table (n : ℕ) := Tab (Bits n)

/-- Expand every column in a common basis of the column space. -/
theorem factor (A : Tab ι) : Sep A.rank A := by
  let U := Submodule.span F (Set.range A.col)
  let b := Module.finBasisOfFinrankEq F U A.rank_eq_finrank_span_cols.symm
  let C (y : ι) : U := ⟨A.col y, Submodule.subset_span (Set.mem_range_self y)⟩
  refine ⟨fun i x => (b i : ι → F) x, fun i y => b.repr (C y) i, ?_⟩
  intro x y
  have h := congrArg (fun v : U => (v : ι → F) x) (b.sum_repr (C y))
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, mul_comm] using! h.symm

omit [Fintype ι] in
private theorem sep_neg {r : ℕ} {A : Tab ι} (h : Sep r A) : Sep r (-A) := by
  obtain ⟨f,g,hfg⟩ := h
  exact ⟨fun i x => -f i x, g, by simp [hfg, neg_mul, Finset.sum_neg_distrib]⟩

def shift (A : Table n) (d : Pair n) : Table n :=
  Matrix.of fun x y => walsh n F x d.2 * walsh n F d.1 (y+d.2) * A (x+d.1) (y+d.2)

theorem shift_sep (A : Table n) (d : Pair n) : Sep A.rank (shift A d) := by
  obtain ⟨f,g,hfg⟩ := factor A
  refine ⟨fun i x => walsh n F x d.2 * f i (x+d.1),
          fun i y => walsh n F d.1 (y+d.2) * g i (y+d.2), ?_⟩
  intro x y
  simp only [shift, Matrix.of_apply, hfg, Finset.mul_sum]
  exact Fintype.sum_congr _ _ (fun _ => by ring)

private def sign (z : ZMod 2) : F := if z = 0 then 1 else -1

private theorem sign_add : ∀ z w : ZMod 2, sign (z+w) = sign z * sign w := by decide

private theorem shift_walsh (x y : Bits n) (d : Pair n) :
    walsh n F x y = walsh n F x d.2 * walsh n F d.1 (y+d.2) *
      walsh n F (x+d.1) (y+d.2) := by
  have h (u v : Bits n) : walsh n F u v = sign (∑ i, u i * v i) := rfl
  have h₁ : walsh n F (x+d.1) (y+d.2) =
      walsh n F x (y+d.2) * walsh n F d.1 (y+d.2) := by
    simp only [h, Pi.add_apply, add_mul, Finset.sum_add_distrib, sign_add]
  have h₂ : walsh n F x (y+d.2) = walsh n F x y * walsh n F x d.2 := by
    simp only [h, Pi.add_apply, mul_add, Finset.sum_add_distrib, sign_add]
  have hs (u v : Bits n) : walsh n F u v ^ 2 = 1 := by
    rw [h]
    exact (show ∀ z, sign z ^ 2 = 1 by decide) _
  rw [h₁,h₂]
  linear_combination -walsh n F x y * walsh n F d.1 (y+d.2)^2 * hs x d.2 -
    walsh n F x y * hs d.1 (y+d.2)

def wrong (t a : F) : ℝ := if t = a then 0 else 1
def err (A : Table n) (z : Pair n) : ℝ := wrong (walsh n F z.1 z.2) (A z.1 z.2)

theorem err_shift (A : Table n) (d z : Pair n) : err (shift A d) z = err A (z+d) := by
  have hn (x y : Bits n) : walsh n F x y ≠ 0 := by
    simp only [walsh, Matrix.of_apply]
    split <;> decide
  unfold err wrong
  rw [shift_walsh z.1 z.2 d, shift, Matrix.of_apply]
  simp only [mul_right_inj' (mul_ne_zero (hn z.1 d.2) (hn d.1 (z.2+d.2))),
    Prod.fst_add, Prod.snd_add]

theorem sum_err (A : Table n) : ∑ z, err A z = (edits (walsh n F) A : ℝ) := by
  simp only [Fintype.sum_prod_type, err, wrong, edits, Finset.card_filter, Nat.cast_sum]
  apply Fintype.sum_congr
  intro x
  apply Fintype.sum_congr
  intro y
  by_cases h : walsh n F x y = A x y <;> simp [h]

/-- Fill every zero by 1, leaving the two signs untouched. -/
def fillZeros (A : Table n) : Table n :=
  A + (Matrix.of fun _ _ => (1:F)) + (-entryMul A A)

theorem fill_rank (A : Table n) :
    (fillZeros A).rank ≤ A.rank + 1 + A.rank^2 := by
  have ho : Sep 1 (Matrix.of fun _ _ : Bits n => (1:F)) :=
    ⟨fun _ _ => 1, fun _ _ => 1, by simp⟩
  rw [sq]
  exact (rank_sum_le _ _).trans (Nat.add_le_add
    ((rank_sum_le _ _).trans (Nat.add_le_add (le_refl _) ho.rank))
    (sep_neg ((factor A).entry (factor A))).rank)

theorem walsh_nz (x y : Bits n) : walsh n F x y ≠ 0 := by
  simp only [walsh, Matrix.of_apply]
  split <;> decide

private theorem fill_nz (A : Table n) (x y : Bits n) : fillZeros A x y ≠ 0 :=
  (show ∀ a : F, a+1+ -(a*a) ≠ 0 by decide) (A x y)

theorem fill_error (A : Table n) (z : Pair n) : err (fillZeros A) z ≤ err A z := by
  have ht := walsh_nz z.1 z.2
  have he : walsh n F z.1 z.2 = A z.1 z.2 → walsh n F z.1 z.2 = fillZeros A z.1 z.2 :=
    (show ∀ t a : F, t ≠ 0 → t = a → t = a + 1 + -(a*a) by decide) _ _ ht
  unfold err wrong
  split_ifs <;> norm_num
  tauto

/-- Evaluate a sign-cube function on a family of matrices, entry by entry. -/
private def applySigns {k : ℕ} (A : Fin k → Tab ι) (f : (Fin k → F) → F) : Tab ι :=
  Matrix.of fun x y => f (fun i => A i x y)

/-- Multilinear interpolation. Split off the first coordinate as C + x₀ D
    using the two indicator polynomials (1 ± x₀)/2. The rank bound therefore
    multiplies by at most 1+R at each coordinate. -/
private theorem signs_rank {k R : ℕ} (A : Fin k → Tab ι)
    (hr : ∀ i, (A i).rank ≤ R) (hn : ∀ i x y, A i x y ≠ 0)
    (f : (Fin k → F) → F) : (applySigns A f).rank ≤ (1+R)^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply Sep.rank
    refine ⟨fun _ _ => f (fun _ => 0), fun _ _ => 1, ?_⟩
    intro x y
    simp only [applySigns,Matrix.of_apply,Fintype.sum_unique,mul_one]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    let B (i : Fin k) := A i.succ
    let C := fun z : Fin k → F => (f (Fin.cons 1 z) + f (Fin.cons (-1) z)) / 2
    let D := fun z : Fin k → F => (f (Fin.cons 1 z) - f (Fin.cons (-1) z)) / 2
    have hb := ih B (fun i => hr i.succ) (fun i => hn i.succ)
    have he : applySigns A f = applySigns B C + entryMul (A 0) (applySigns B D) := by
      ext x y
      let v := fun i : Fin (k+1) => A i x y
      let z := fun i : Fin k => B i x y
      have hv : v = Fin.cons (v 0) z := by
        ext i
        cases i using Fin.cases <;> simp [v,z,B]
      change f v = C z + v 0 * D z
      have h₀ : v 0 = 1 ∨ v 0 = -1 :=
        (show ∀ a : F, a ≠ 0 → a = 1 ∨ a = -1 by decide) _ (hn _ x y)
      conv_lhs => rw [hv]
      unfold C D
      have htwo : (2:F) ≠ 0 := by decide
      rcases h₀ with h₀|h₀ <;> rw [h₀] <;> field_simp <;> ring
    rw [he,pow_succ',add_mul,one_mul]
    exact (rank_sum_le _ _).trans (Nat.add_le_add (hb C)
      (((factor (A 0)).entry (factor (applySigns B D))).rank.trans (Nat.mul_le_mul (hr 0) (hb D))))

variable {k : ℕ}
def majority (v : Fin k → F) : F :=
  if (∑ i, wrong 1 (v i)) < (k:ℝ)/2 then 1 else -1

theorem majority_correct (v : Fin k → F) (t : F) (ht : t ≠ 0)
    (hv : ∀ i, v i ≠ 0) (he : (∑ i, wrong t (v i)) < (k:ℝ)/2) : t = majority v := by
  unfold majority
  rcases (show ∀ a : F, a ≠ 0 → a = 1 ∨ a = -1 by decide) _ ht with rfl|rfl
  · rw [ite_eq_left he]
  · have hx : (∑ i, wrong 1 (v i)) + (∑ i, wrong (-1) (v i)) = (k:ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hh (i : Fin k) : wrong 1 (v i) + wrong (-1) (v i) = 1 := by
        rcases (show ∀ a : F, a ≠ 0 → a = 1 ∨ a = -1 by decide) _ (hv i) with h|h <;>
          rw [h] <;> norm_num [wrong, show (1:F) ≠ -1 by decide, show (-1:F) ≠ 1 by decide]
      simp [hh]
    rw [ite_eq_right (by linarith)]

def trial (A : Table n) (d : Votes n k) : Table n :=
  applySigns (fun i => shift (fillZeros A) (d i)) majority

private theorem shift_nz (A : Table n) (d : Pair n) (x y : Bits n) :
    shift (fillZeros A) d x y ≠ 0 :=
  mul_ne_zero (mul_ne_zero (walsh_nz _ _) (walsh_nz _ _)) (fill_nz A _ _)

theorem trial_rank (A : Table n) (d : Votes n k) :
    (trial A d).rank ≤ (1+(A.rank+1+A.rank^2))^k :=
  signs_rank _ (fun i => (shift_sep (fillZeros A) (d i)).rank.trans (fill_rank A))
    (fun i => shift_nz A (d i)) majority

theorem trial_correct (A : Table n) (d : Votes n k) (z : Pair n)
    (he : (∑ i, err A (z+d i)) < (k:ℝ)/2) : walsh n F z.1 z.2 = trial A d z.1 z.2 := by
  apply majority_correct (fun i => shift (fillZeros A) (d i) z.1 z.2) _ (walsh_nz _ _)
    (fun i => shift_nz A _ _ _)
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => ?_)) he
  exact (err_shift (fillZeros A) (d i) z).le.trans (fill_error A _)

#print axioms fill_rank
#print axioms trial_rank
#print axioms trial_correct
end
end RectangleRigidity.ErrorLower
