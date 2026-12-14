import PauliLift

/-! From translated restrictions to a short list of sparse columns. -/
namespace PauliLift
noncomputable section
open scoped Classical
open Module LinearMap

variable {K ι I : Type} [Field K] [Fintype ι] {D ℓ : ℕ}

def weight (x : ι → K) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

theorem weight_smul (c : K) (x : ι → K) : weight (c • x) ≤ weight x := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.mp hi).2
    (by simp [h])⟩

theorem weight_add (x y : ι → K) : weight (x+y) ≤ weight x + weight y := by
  unfold weight
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  by_cases hx : x i = 0
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [hx] using h⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)

/-- A rank-bounded spanning matrix can be replaced by independent columns
    drawn from it, padded with zeros to the prescribed width. -/
private theorem compress {m : ℕ} (A J : Matrix ι ι K)
    (hspan : range A.mulVecLin ≤ range J.mulVecLin) (hr : J.rank ≤ m)
    (hw : ∀ j, weight (J.col j) ≤ D) :
    ∃ (X : Matrix ι (Fin m) K) (C : Matrix (Fin m) ι K),
      A = X * C ∧ ∀ j, weight (X.col j) ≤ D := by
  obtain ⟨κ,a,ha,hspan',hli⟩ := exists_linearIndependent' K J.col
  let : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ ≤ m := by
    rw [← finrank_span_eq_card hli, hspan', ← Matrix.rank_eq_finrank_span_cols]
    exact hr
  let e := Fintype.equivFin κ
  let v := fun j : Fin m => if h : j.val < Fintype.card κ then
    J.col (a (e.symm ⟨j,h⟩)) else 0
  let X : Matrix ι (Fin m) K := Matrix.of fun i j => v j i
  have hs : range A.mulVecLin ≤ range X.mulVecLin := by
    refine hspan.trans ?_
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, ← hspan']
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    refine ⟨(e k).castLE hcard,?_⟩
    change v _ = J.col (a k)
    simp [v]
  have hcols (j : ι) : A.col j ∈ range X.mulVecLin := by
    apply hs
    exact ⟨Pi.single j 1, A.mulVec_single_one j⟩
  choose c hc using (fun j => (LinearMap.mem_range.mp (hcols j)))
  refine ⟨X, Matrix.of (fun i j => c j i), ?_, ?_⟩
  · ext i j
    exact (congrFun (hc j) i).symm
  · intro j
    change weight (v j) ≤ D
    unfold v
    split
    · exact hw _
    · simp [weight]

/-- If J sends the kernel of F into its image, its rank is at most twice
    the rank of F. The loss outside the kernel is at most one more rank. -/
theorem rank_bound (F J : Module.End K (ι → K))
    (h : range (J.domRestrict (ker F)) ≤ range F) :
    finrank K (range J) ≤ 2 * finrank K (range F) := by
  have hj := J.finrank_range_add_finrank_ker
  have hf := F.finrank_range_add_finrank_ker
  have hk := (J.domRestrict (ker F)).finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono h
  rw [ker_domRestrict, ← (ker F).finrank_map_subtype_eq, Submodule.map_comap_subtype] at hk
  have hker := Submodule.finrank_mono (show ker F ⊓ ker J ≤ ker J from inf_le_right)
  omega

variable [Infinite K] [Nonempty ι] [DecidableEq ι] [Fintype I] [Nonempty I]

/-- Each translated restriction has a sparse representative on the whole
    space. The same combination represents the final surjective map. -/
theorem sparse_columns (A : Matrix ι ι K) (P : I → (ι → K) ≃ₗ[K] (ι → K))
    (hirr : PauliAverage.Irreducible P) (hp : ∀ U, PauliAverage.Permutes P U)
    (hstep : ∀ i, ∃ J : Module.End K (ι → K),
      (∀ w ∈ ker A.mulVecLin, J w = A.mulVecLin (P i w)) ∧
      ∀ j, weight (J (Pi.single j 1)) ≤ 2*D)
    (hℓ : (A.rank : ℝ) * (2*A.rank / (Fintype.card ι : ℝ))^ℓ < 1) :
    ∃ (X : Matrix ι (Fin (2*A.rank)) K) (C : Matrix (Fin (2*A.rank)) ι K),
      A = X * C ∧ ∀ j, weight (X.col j) ≤ 2*ℓ*D := by
  let F := A.mulVecLin
  let cost := fun (m : ℕ) (B : ker F →ₗ[K] range F) =>
    ∃ J : Module.End K (ι → K), (∀ w : ker F, J w = (B w : ι → K)) ∧
      ∀ j, weight (J (Pi.single j 1)) ≤ 2*m*D
  have h0 : cost 0 0 := ⟨0,fun _ => rfl,by simp [weight]⟩
  have step : ∀ m B, cost m B → ∀ i (t : K),
      cost (m+1) (B + t • (F.rangeRestrict.comp (P i).toLinearMap).domRestrict (ker F)) := by
    rintro m B ⟨J,hJ,hw⟩ i t
    obtain ⟨L,hL,hl⟩ := hstep i
    refine ⟨J + t • L, ?_, ?_⟩
    · intro w
      change J w + t • L w = (B w : ι → K) + t • F (P i w)
      rw [hJ, hL _ w.property]
    · intro j
      refine (weight_add (J (Pi.single j 1)) (t • L (Pi.single j 1))).trans ?_
      refine (Nat.add_le_add (hw j) ((weight_smul _ _).trans (hl j))).trans ?_
      exact le_of_eq (by ring)
  have hd : finrank K (ker F) + finrank K (range F) = finrank K (ι → K) := by
    rw [add_comm, F.finrank_range_add_finrank_ker]
  have hn : 0 < finrank K (ι → K) := by rw [finrank_pi]; exact Fintype.card_pos
  have ht : (finrank K (range F) : ℝ) *
      (2*finrank K (range F) / finrank K (ι → K))^ℓ < 1 := by
    rw [finrank_pi]
    exact hℓ
  obtain ⟨B,⟨J,hJ,hw⟩,hB⟩ :=
    full_image P hirr hp (ker F) F.rangeRestrict F.range_rangeRestrict hd hn cost h0 step ht
  have him : range (J.domRestrict (ker F)) = range F := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      change J w ∈ range F
      rw [hJ]
      exact (B w).property
    · intro hy
      obtain ⟨w,hw⟩ := hB ⟨y,hy⟩
      exact ⟨w, (hJ w).trans (congrArg Subtype.val hw)⟩
  have htJ : (LinearMap.toMatrix' J).mulVecLin = J := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  refine compress A (LinearMap.toMatrix' J) ?_ ?_ ?_
  · rw [htJ]
    change range F ≤ range J
    rw [← him]
    exact range_comp_le_range (ker F).subtype J
  · rw [Matrix.rank, htJ]
    exact rank_bound F J him.le
  · intro j
    exact hw j

#print axioms sparse_columns
end
end PauliLift
