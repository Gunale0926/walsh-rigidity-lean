import PauliLiftColumns

/-! Greedy covering in Lemma 6.1. In the tensor-power application, U is
    the tensor product of the kernels, and a sparse representative of A
    on a translate of U contributes at most b more columns to the span. -/
namespace RectangleRigidity
open Module LinearMap PauliLift
open scoped Classical
noncomputable section

variable {ι I K : Type} [Field K] [Fintype ι] {b d : ℕ}

/-- Pick an independent subset of the columns of a single representative. -/
private theorem sparse_basis (J : Matrix ι ι K) (hr : J.rank ≤ b)
    (hw : ∀ j, weight (J.col j) ≤ d) :
    ∃ S : Finset (ι → K), S.card ≤ b ∧ (∀ v ∈ S, weight v ≤ d) ∧
      range J.mulVecLin ≤ Submodule.span K (S : Set (ι → K)) := by
  obtain ⟨κ,a,ha,hspan,hli⟩ := exists_linearIndependent' K J.col
  let : Fintype κ := Fintype.ofInjective a ha
  let S := Finset.univ.image (J.col ∘ a)
  refine ⟨S, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← finrank_span_eq_card hli, hspan,
      ← Matrix.rank_eq_finrank_span_cols]
    exact hr
  · intro v hv
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
    exact hw _
  · rw [Matrix.range_mulVecLin, ← hspan]
    simp [S, Function.comp_def]

/-- Put the selected columns into a rectangular matrix, padding by zeros. -/
private theorem sparse_matrix (A : Matrix ι ι K) (S : Finset (ι → K))
    (hcard : S.card ≤ b) (hw : ∀ v ∈ S, weight v ≤ d)
    (hspan : range A.mulVecLin ≤ Submodule.span K (S : Set (ι → K))) :
    ∃ (X : Matrix ι (Fin b) K) (C : Matrix (Fin b) ι K),
      A = X * C ∧ ∀ j, weight (X.col j) ≤ d := by
  rw [← Fintype.card_coe] at hcard
  let e := Fintype.equivFin (↥S)
  let v := fun j : Fin b => if h : j.val < Fintype.card (↥S) then
    (e.symm ⟨j,h⟩).val else 0
  let X : Matrix ι (Fin b) K := Matrix.of fun i j => v j i
  have hs : range A.mulVecLin ≤ range X.mulVecLin := by
    refine hspan.trans ?_
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_mono
    intro w hw
    let k : ↥S := ⟨w,hw⟩
    refine ⟨(e k).castLE hcard,?_⟩
    change v _ = k.val
    unfold v
    split
    · exact congrArg Subtype.val (e.symm_apply_apply k)
    · exact False.elim (by rename_i h; exact h (e k).isLt)
  have hcols (j : ι) : A.col j ∈ range X.mulVecLin := by
    apply hs
    exact ⟨Pi.single j 1, A.mulVec_single_one j⟩
  choose c hc using (fun j => (LinearMap.mem_range.mp (hcols j)))
  refine ⟨X, Matrix.of (fun i j => c j i), ?_, ?_⟩
  · ext i j
    exact (congrFun (hc j) i).symm
  · intro j
    change weight (v j) ≤ d
    unfold v
    split
    · exact hw _ (e.symm _).property
    · simp [weight]

/-- Cover the full space by l translates of U. At each step add a column
    basis of the sparse representative on the chosen translate. -/
theorem greedy_sparse [Nonempty ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    {b d l : ℕ} (P : I → (ι → K) ≃ₗ[K] (ι → K)) (hirr : PauliAverage.Irreducible P)
    (U : Submodule K (ι → K)) (hp : PauliAverage.Permutes P U) (A : Matrix ι ι K)
    (hstep : ∀ i, ∃ J : Matrix ι ι K,
      (∀ v ∈ U, J.mulVec v = A.mulVec (P i v)) ∧ J.rank ≤ b ∧
      ∀ j, weight (J.col j) ≤ d)
    (hcontract : (Fintype.card ι : ℝ)*(1-(finrank K U : ℝ)/Fintype.card ι)^l < 1) :
    ∃ (X : Matrix ι (Fin (l*b)) K) (C : Matrix (Fin (l*b)) ι K),
      A = X * C ∧ ∀ j, weight (X.col j) ≤ d := by
  let N := Fintype.card ι
  let q := 1-(finrank K U : ℝ)/N
  have hN : 0 < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hU : finrank K U ≤ N := by simpa [finrank_pi,N] using U.finrank_le
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hN).mpr (by exact_mod_cast hU))
  have iter (m : ℕ) : ∃ (W : Submodule K (ι → K)) (S : Finset (ι → K)),
      ((N-finrank K W : ℕ) : ℝ) ≤ N*q^m ∧ S.card ≤ m*b ∧
      (∀ v ∈ S, weight v ≤ d) ∧
      W.map A.mulVecLin ≤ Submodule.span K (S : Set (ι → K)) := by
    induction m with
    | zero => exact ⟨⊥,∅,by simp,by simp,by simp,by simp⟩
    | succ m ih =>
      obtain ⟨W,S,hcod,hcard,hw,hspan⟩ := ih
      obtain ⟨i,hi⟩ := PauliAverage.greedy_codimension P hirr U hp W
      rw [finrank_pi] at hi
      obtain ⟨J,hJ,hr,hcol⟩ := hstep i
      obtain ⟨T,hT,hwt,hbasis⟩ := sparse_basis J hr hcol
      let W' := W ⊔ U.map (P i).toLinearMap
      refine ⟨W',S ∪ T,?_,?_,?_,?_⟩
      · have hi' : ((N-finrank K W' : ℕ) : ℝ) * N ≤
            ((N-finrank K W : ℕ) : ℝ) * ((N-finrank K U : ℕ) : ℝ) := by
          exact_mod_cast hi
        have he : ((N-finrank K U : ℕ) : ℝ) = q*N := by
          rw [Nat.cast_sub hU]
          unfold q
          rw [sub_mul,one_mul,div_mul_cancel₀ _ hN.ne']
        rw [he, ← mul_assoc] at hi'
        rw [pow_succ, ← mul_assoc]
        exact (le_of_mul_le_mul_right hi' hN).trans (mul_le_mul_of_nonneg_right hcod hq)
      · rw [Nat.succ_mul]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hcard hT)
      · intro v hv
        exact (Finset.mem_union.mp hv).elim (hw v) (hwt v)
      · unfold W'
        rw [Submodule.map_sup, Finset.coe_union, Submodule.span_union]
        refine sup_le_sup hspan (le_trans ?_ hbasis)
        rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨v,hJ v hv⟩
  obtain ⟨W,S,hcod,hcard,hw,hspan⟩ := iter l
  have hz : N-finrank K W < 1 := by exact_mod_cast hcod.trans_lt hcontract
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_pi]
    have hle : finrank K W ≤ N := by simpa [finrank_pi,N] using W.finrank_le
    exact le_antisymm hle (by change N ≤ _; omega))
  rw [htop, Submodule.map_top] at hspan
  exact sparse_matrix A S hcard hw hspan

#print axioms greedy_sparse
end
end RectangleRigidity
