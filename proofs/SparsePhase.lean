import SparseFactor
import SpectralBridge

/-! A sparse factorization is a local restriction of the phase of C ⊗ J.
    The extra all-ones matrix J supplies the two independent slot indices.
    The diagonal summation below uses the phase coordinates from OpenAI/math,
    FiniteFourier/PhasePrice.lean and PhaseContraction.lean. -/
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
namespace RectangleRigidity
open Matrix Finset
open scoped Classical Kronecker
noncomputable section

private abbrev Legs (G : Type) := ∀ i, phaseLeg G G i
private def splitLegs (G : Type) : Legs G ≃ (G × G) × (G × G) :=
  ⟨fun z => ((z 0,z 1),(z 2,z 3)),
   fun p => phaseCoordinates p.1.1 p.1.2 p.2.1 p.2.2,
   fun z => by funext i; fin_cases i <;> rfl, fun _ => rfl⟩

variable {ι J K : Type} [Field K] [Fintype ι] [Fintype J]
private theorem diagonal_sum (M : Matrix J J K) (f : Legs J → K) :
    (∑ z : Legs J, (phaseRaw M).coeff z * f z) =
      ∑ a, ∑ b, M a b * f (phaseCoordinates a b a b) := by
  rw [← Equiv.sum_comp (splitLegs J).symm,Fintype.sum_prod_type]
  simp_rw [show ∀ p q : J × J, (phaseRaw M).coeff ((splitLegs J).symm (p,q)) =
    if q = p then M p.1 p.2 else 0 from by
      intro p q
      change (if q.1 = p.1 ∧ q.2 = p.2 then M q.1 q.2 else 0) = _
      by_cases he : q = p
      · subst q;simp
      · simp [he,← Prod.ext_iff],ite_mul,zero_mul]
  simp only [sum_ite_eq',mem_univ,ite_true]
  rw [Fintype.sum_prod_type]
  rfl

def fullOnes (d : ℕ) (K : Type) [Field K] : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun _ _ => 1

private def gates {β : Fin 4 → Type} (a : β 0) (b : β 1) (c : β 2) (d : β 3) :
    ∀ j, β j :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => i.elim0))))

private theorem same_sum {G : Type} {i j : Fintype G} (f : G → K) :
    (@Finset.univ G i).sum f = (@Finset.univ G j).sum f := by
  rw [Subsingleton.elim i j]

set_option maxHeartbeats 640000 in
theorem sparse_phase_restricts {d : ℕ} (X Y : Matrix ι J K) (M : Matrix J J K)
    (hX : ∀ j, (univ.filter fun i => X i j ≠ 0).card ≤ d)
    (hY : ∀ j, (univ.filter fun i => Y i j ≠ 0).card ≤ d) :
    (phaseRaw (X*M*Yᵀ)).Restricts (phaseRaw (M ⊗ₖ fullOnes d K)) := by
  obtain ⟨U,V,hUV⟩ := factor_slots X hX
  obtain ⟨R,S,hRS⟩ := factor_slots Y hY
  let T : ∀ j, phaseLeg ι ι j → phaseLeg (J × Fin d) (J × Fin d) j → K :=
    gates (fun x p => U x p.1 p.2) (fun y p => R y p.1 p.2)
      (fun x p => V x p.1 p.2) (fun y p => S y p.1 p.2)
  refine ⟨T,fun z => ?_⟩
  have collapse := diagonal_sum (M ⊗ₖ fullOnes d K) (fun v => ∏ i, T i (z i) (v i))
  refine (phaseRaw_coeff (X*M*Yᵀ) z).trans (Eq.trans ?_ (collapse.symm.trans ?_))
  case refine_2 => exact same_sum _
  let x : ι := z 0
  let y : ι := z 1
  let u : ι := z 2
  let v : ι := z 3
  simp only [Fintype.sum_prod_type,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change phaseEntry (X*M*Yᵀ) x y u v =
    ∑ a, ∑ i, ∑ b, ∑ j, (M a b * 1) * (U x a i * (R y b j * (V u a i * S v b j)))
  have hh (a b : J) :
      (∑ i, ∑ j, (M a b * 1) * (U x a i * (R y b j * (V u a i * S v b j)))) =
      M a b * ((if x = u then X x a else 0) * (if y = v then Y y b else 0)) := by
    rw [← hUV,← hRS,sum_mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have he (a : J) :
      (∑ i, ∑ b, ∑ j, (M a b * 1) * (U x a i * (R y b j * (V u a i * S v b j)))) =
      ∑ b, M a b * ((if x = u then X x a else 0) * (if y = v then Y y b else 0)) := by
    rw [sum_comm]
    exact sum_congr rfl (fun b _ => hh a b)
  simp_rw [he]
  unfold phaseEntry
  by_cases hx : x = u <;> by_cases hy : y = v <;> simp [hx,hy,Matrix.mul_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms sparse_phase_restricts
end
end RectangleRigidity
