import PauliAverage
import MatrixRigidity

/-! Two independent systems of translations on a square character table.
    Index permutations allow arbitrary enumerations of the dual group. -/
namespace RectangleRigidity.AbelianSym
noncomputable section
open scoped Classical
open Matrix
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- Translations written solely in terms of the chosen enumeration. -/
structure Shifts (ι : Type) where
  move : ι → Equiv.Perm ι
  comm : ∀ a b, move a b = move b a
  comp : ∀ a b x, move b (move a x) = move (move a b) x

/-- Multiplicativity in each variable, with an inverse to separate coordinates. -/
structure Pairing (F : Matrix ι ι K) where
  row : Shifts ι
  col : Shifts ι
  rows : ∀ a b x, F (row.move a b) x = F a x * F b x
  cols : ∀ a b x, F x (col.move a b) = F x a * F x b
  nz : ∀ a b, F a b ≠ 0
  dual : Matrix ι ι K
  left : dual * F = 1
  right : F * dual = 1

namespace Pairing
variable {F : Matrix ι ι K} (H : Pairing F)

def transpose : Pairing Fᵀ where
  row := H.col
  col := H.row
  rows := H.cols
  cols := H.rows
  nz a b := H.nz b a
  dual := H.dualᵀ
  left := by rw [← Matrix.transpose_mul, H.right, Matrix.transpose_one]
  right := by rw [← Matrix.transpose_mul, H.left, Matrix.transpose_one]

def act (p : ι × ι) : (ι → K) ≃ₗ[K] (ι → K) where
  toFun f x := F p.2 x * f (H.col.move p.1 x)
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]
  invFun f x := (F p.2 ((H.col.move p.1).symm x))⁻¹ * f ((H.col.move p.1).symm x)
  left_inv f := by funext x; simp [H.nz]
  right_inv f := by funext x; simp [H.nz]

theorem act_apply (p : ι × ι) (f : ι → K) (x : ι) :
    H.act p f x = F p.2 x * f (H.col.move p.1 x) := rfl

theorem act_single (p : ι × ι) (j : ι) :
    H.act p (Pi.single j 1) = F p.2 ((H.col.move p.1).symm j) •
      Pi.single ((H.col.move p.1).symm j) 1 := by
  funext i
  simp only [act_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ← Equiv.eq_symm_apply]
  split <;> simp_all

theorem permutes (U : Submodule K (ι → K)) : PauliAverage.Permutes H.act U := by
  intro p
  let e := Equiv.prodCongr (H.col.move p.1) (H.row.move p.2)
  refine ⟨e,fun q => ?_⟩
  have he : (H.act p).toLinearMap.comp (H.act q).toLinearMap =
      F q.2 p.1 • (H.act (e q)).toLinearMap := by
    apply LinearMap.ext
    intro f
    funext x
    change H.act p (H.act q f) x =
      F q.2 p.1 * H.act (H.col.move p.1 q.1, H.row.move p.2 q.2) f x
    simp only [act_apply, H.cols, H.rows, H.col.comp]
    ring
  rw [← Submodule.map_comp, he, Submodule.map_smul _ _ _ (H.nz _ _)]

/-- The inverse table projects a translate onto one coordinate. -/
private theorem project (f : ι → K) (j a : ι) :
    (∑ b, H.dual j b • H.act (a,b) f) = Pi.single j (f (H.col.move a j)) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, act_apply, ← mul_assoc,
    ← Finset.sum_mul, ← Matrix.mul_apply, H.left, Matrix.one_apply, Pi.single_apply]
  by_cases h : i = j
  · subst i; simp
  · simp [h, Ne.symm h]

theorem irreducible : PauliAverage.Irreducible H.act := by
  intro U hU
  by_cases hu : U = ⊥
  · exact Or.inl hu
  right
  obtain ⟨f,hf,hne⟩ := U.ne_bot_iff.mp hu
  obtain ⟨j,hj⟩ : ∃ j, f j ≠ 0 := Function.ne_iff.mp hne
  have hsingle (i : ι) : Pi.single i (1 : K) ∈ U := by
    let a := (H.col.move i).symm j
    have he : H.col.move a i = j := (H.col.comm a i).trans ((H.col.move i).apply_symm_apply j)
    apply (U.smul_mem_iff hj).mp
    rw [← Pi.single_smul, smul_eq_mul, mul_one, ← he, ← H.project f i a]
    apply U.sum_mem
    intro b _
    apply U.smul_mem
    rw [← hU (a,b)]
    exact ⟨f,hf,rfl⟩
  apply Submodule.eq_top_iff'.mpr
  intro v
  have he : (∑ i, v i • Pi.single i (1 : K)) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← he]
  exact U.sum_mem (fun i _ => U.smul_mem _ (hsingle i))

end Pairing
#print axioms Pairing.permutes
#print axioms Pairing.irreducible
end
end RectangleRigidity.AbelianSym
