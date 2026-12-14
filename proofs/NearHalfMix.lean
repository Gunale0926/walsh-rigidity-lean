import ErrorLowerMajority
import Mathlib.Analysis.Complex.Norm

/-! Corollary 4.2. Adding approximations on independent blocks multiplies
    their complex correlations. At the end choose a majority sign on each
    fiber of the ternary sum and implement it by quadratic interpolation. -/
namespace RectangleRigidity.NearHalf
open Formula ErrorLower Finset Real
noncomputable section
variable {m n : ℕ}

private def v (a : F) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1
private def c (a : F) : ℤ := if a = 0 then 2 else -1

/-- The character a ↦ ω^a, with ω = (−1+i√3)/2. -/
private def chi (a : F) : ℂ := ⟨(c a:ℝ)/2, (v a:ℝ)*√3/2⟩

private theorem chi_add (x y : F) : chi (x+y) = chi x * chi y := by
  have hr : 2*(c (x+y):ℝ) = c x * (c y:ℝ) - 3*v x*(v y:ℝ) := by
    exact_mod_cast (show ∀ a b : F, 2*c (a+b) = c a*c b - 3*v a*v b by decide) x y
  have hi : 2*(v (x+y):ℝ) = v x * (c y:ℝ) + c x*(v y:ℝ) := by
    exact_mod_cast (show ∀ a b : F, 2*v (a+b) = v a*c b + c a*v b by decide) x y
  apply Complex.ext <;> simp only [chi,Complex.mul_re,Complex.mul_im]
  · linarith only [hr,congrArg (fun t : ℝ => t*v x*v y)
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  · linarith only [congrArg (fun t : ℝ => t*√3) hi]

private theorem norm_chi (x : F) : ‖chi x‖ = 1 := by
  have h : (c x:ℝ)^2 + 3*(v x:ℝ)^2 = 4 := by
    exact_mod_cast (show ∀ a : F, (c a)^2 + 3*(v a)^2 = 4 by decide) x
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hs : (chi x).re^2 + (chi x).im^2 = 1 := by
    simp only [chi,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h]
  rw [hs,Real.sqrt_one]

private def sign (z : Pair n) : ℝ := v (walsh n F z.1 z.2)
private def point (A : Table n) (z : Pair n) : ℂ := sign z • chi (A z.1 z.2)
def score (A : Table n) : ℝ := ‖∑ z, point A z‖

private def miss (x y : F) : ℤ := if x = y then 0 else 1
private theorem wrong_cast (x y : F) : wrong x y = (miss x y : ℝ) := by
  simp [miss, wrong, apply_ite]

private theorem nz (z : Pair n) : walsh n F z.1 z.2 ≠ 0 := by
  simp only [walsh, Matrix.of_apply]; split <;> decide

private theorem total (n : ℕ) : ∑ _z : Pair n, (1:ℝ) = (4:ℝ)^n := by
  simp [Pair, Bits, ZMod.card, ← mul_pow]

theorem score_lower (A : Table n) :
    ((4:ℝ)^n - 2 * edits (walsh n F) A) * (√3/2) ≤ score A := by
  apply le_trans _ (Complex.im_le_norm _)
  rw [← total, ← sum_err, mul_sum, ← sum_sub_distrib, sum_mul, Complex.im_sum]
  apply sum_le_sum
  intro z _
  have h : 1 - 2*err A z ≤ sign z * v (A z.1 z.2) := by
    unfold err sign
    rw [wrong_cast]
    exact_mod_cast (show ∀ x y : F, x ≠ 0 → 1-2*miss x y ≤ v x*v y by decide) _ _ (nz z)
  refine le_trans (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ √3/2)) ?_
  simp only [point,Complex.smul_im,smul_eq_mul,chi]
  exact le_of_eq (by ring)

private def imbalance (A : Table n) (a : F) : ℝ :=
  ∑ z : Pair n, if A z.1 z.2 = a then sign z else 0

private theorem group_fibers {E : Type} [AddCommMonoid E] [Module ℝ E]
    (A : Table n) (g : F → E) :
    ∑ z : Pair n, sign z • g (A z.1 z.2) = ∑ a : F, imbalance A a • g a := by
  simp only [imbalance, Finset.sum_smul]
  rw [sum_comm (s := (univ : Finset F))]
  apply sum_congr rfl
  intro z _
  simp [ite_smul]

private def majority (A : Table n) (a : F) : F := if 0 ≤ imbalance A a then 1 else -1

private theorem majority_nz (A : Table n) (a : F) : majority A a ≠ 0 := by
  unfold majority; split <;> decide

private theorem majority_bound (A : Table n) :
    score A ≤ ∑ z : Pair n, sign z • (v (majority A (A z.1 z.2)) : ℝ) := by
  unfold score point
  rw [group_fibers A chi, group_fibers A (fun a => (v (majority A a) : ℝ))]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro a _
  rw [norm_smul, Real.norm_eq_abs, norm_chi, mul_one,smul_eq_mul]
  unfold majority
  split
  · rename_i ha
    rw [abs_of_nonneg ha, show v 1 = 1 by decide]
    simp
  · rename_i ha
    rw [abs_of_neg (lt_of_not_ge ha),show v (-1) = -1 by decide]
    simp

private def ones (n : ℕ) (a : F) : Table n := Matrix.of fun _ _ => a

private theorem one_rank (n : ℕ) (a : F) : (ones n a).rank ≤ 1 := by
  apply Sep.rank
  exact ⟨fun _ _ => a, fun _ _ => 1, by simp [ones]⟩

private theorem scale_rank (A : Table n) (a : F) : (a • A).rank ≤ A.rank := by
  apply Sep.rank
  obtain ⟨f,g,h⟩ := factor A
  exact ⟨fun i x => a * f i x,g,by simp [h, Finset.mul_sum, mul_assoc]⟩

/-- Interpolation on 0, 1 and −1 has degree at most two. -/
private theorem interpolate (A : Table n) (f : F → F) :
    (Matrix.of (fun x y => f (A x y))).rank ≤ A.rank+1+A.rank*A.rank := by
  let b := f (-1)-f 1
  let c' := -f 0 - f 1 - f (-1)
  have h : Matrix.of (fun x y => f (A x y)) =
      b • A + ones n (f 0) + c' • entryMul A A := by
    ext x y
    have ht : ∀ u a b' e : F,
        (if u = 0 then a else if u = 1 then b' else e) =
        (e-b')*u + a + (-a-b'-e)*(u*u) := by decide
    have hv : ∀ u : F, f u = (if u = 0 then f 0 else if u = 1 then f 1 else f (-1)) := by
      intro u
      rcases (show ∀ t : F, t=0 ∨ t=1 ∨ t= -1 by decide) u with rfl|rfl|rfl <;>
        simp [show (-1 : F) ≠ 1 by decide]
    exact (hv _).trans (ht _ _ _ _)
  rw [h]
  exact (rank_sum_le _ _).trans (Nat.add_le_add
    ((rank_sum_le _ _).trans (Nat.add_le_add (scale_rank _ _) (one_rank n _)))
    ((scale_rank _ _).trans ((factor A).entry (factor A)).rank))

theorem round_score (A : Table n) :
    ∃ B : Table n, B.rank ≤ A.rank+1+A.rank*A.rank ∧
      2*(edits (walsh n F) B : ℝ) ≤ (4:ℝ)^n - score A := by
  let B := Matrix.of (fun x y => majority A (A x y))
  refine ⟨B,interpolate A _,?_⟩
  rw [le_sub_comm, ← total, ← sum_err, mul_sum, ← sum_sub_distrib]
  refine (majority_bound A).trans (sum_le_sum ?_)
  intro z _
  simp only [smul_eq_mul, sign, err, B, Matrix.of_apply, wrong_cast]
  exact_mod_cast (show ∀ x y : F, x ≠ 0 → y ≠ 0 → v x*v y ≤ 1-2*miss x y by decide)
    _ _ (nz z) (majority_nz A _)

private def split (m n : ℕ) : Bits (m+n) ≃ Bits m × Bits n :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private def pairs (m n : ℕ) : Pair (m+n) ≃ Pair m × Pair n :=
  (Equiv.prodCongr (split m n) (split m n)).trans (Equiv.prodProdProdComm _ _ _ _)

private theorem walsh_split (z : Pair (m+n)) :
    walsh (m+n) F z.1 z.2 =
      walsh m F (pairs m n z).1.1 (pairs m n z).1.2 *
      walsh n F (pairs m n z).2.1 (pairs m n z).2.2 := by
  let s : ZMod 2 → F := fun x => if x = 0 then 1 else -1
  change s (∑ i, z.1 i * z.2 i) = _
  rw [← finSumFinEquiv.sum_comp (fun i => z.1 i * z.2 i), Fintype.sum_sum_type]
  rw [show ∀ x y, s (x+y) = s x * s y by decide]
  rfl

private def join (A : Table m) (B : Table n) : Table (m+n) :=
  let f := fun x => (split m n x).1
  let g := fun x => (split m n x).2
  A.submatrix f f + B.submatrix g g

private theorem join_identity (A : Table m) (B : Table n) (z : Pair (m+n)) :
    point (join A B) z = point A (pairs m n z).1 * point B (pairs m n z).2 := by
  have hv (x y : F) : (v (x*y) : ℝ) = (v x:ℝ) * v y := by
    exact_mod_cast (show ∀ x y : F, v (x*y) = v x * v y by decide) x y
  let u := (pairs m n z).1
  let w := (pairs m n z).2
  have hj : join A B z.1 z.2 = A u.1 u.2 + B w.1 w.2 := rfl
  simp only [point, sign, hj, walsh_split z, hv, chi_add, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- The product formula for the correlation follows by reindexing over
    the independent pairs of inputs of the two blocks. -/
theorem join_score (A : Table m) (B : Table n) :
    ∃ C : Table (m+n), C.rank ≤ A.rank + B.rank ∧ score A * score B = score C := by
  refine ⟨join A B,(rank_sum_le _ _).trans
    (Nat.add_le_add (A.rank_submatrix_le _ _) (B.rank_submatrix_le _ _)),?_⟩
  have hp : ∑ z : Pair (m+n), point (join A B) z =
      (∑ u, point A u) * (∑ w, point B w) := by
    simp_rw [join_identity]
    rw [Equiv.sum_comp (pairs m n) (fun p => point A p.1 * point B p.2),
      Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul]
  rw [score,score,score,hp,norm_mul]

#print axioms score_lower
#print axioms round_score
#print axioms join_score
end
end RectangleRigidity.NearHalf
