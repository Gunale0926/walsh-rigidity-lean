import MatrixRigidity

/-! Turn a pair of sparse spanning families into one matrix factorization,
    with a slot for each nonzero in each column. -/
namespace RectangleRigidity
open Matrix Finset
open scoped Classical
noncomputable section
variable {ι J K : Type} [Field K] [Fintype ι] [Fintype J]

private theorem reverse_map (X : Matrix ι J K) :
    ∃ L : Matrix J ι K, X * L * X = X := by
  let f := Matrix.toLin' X
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,v,rfl⟩; exact ⟨v,rfl⟩))
  obtain ⟨l,hl⟩ := LinearMap.exists_extend g
  obtain ⟨L,hL⟩ := Matrix.toLin'.surjective l
  refine ⟨L,Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,hL]
  apply LinearMap.ext
  intro v
  have e : l (f v) = g (f.rangeRestrict v) :=
    DFunLike.congr_fun hl (f.rangeRestrict v)
  have e' := DFunLike.congr_fun hg (f.rangeRestrict v)
  change f (l (f v)) = _
  rw [e]
  exact congrArg Subtype.val e'

theorem two_sided_factor {A : Matrix ι ι K} {X Y : Matrix ι J K}
    {C R : Matrix J ι K} (hX : A = X*C) (hY : Aᵀ = Y*R) :
    ∃ M : Matrix J J K, A = X*M*Yᵀ := by
  obtain ⟨L,hL⟩ := reverse_map X
  have h : X * L * A = A := by rw [hX,← Matrix.mul_assoc,hL]
  refine ⟨L * Rᵀ, ?_⟩
  rw [← Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.transpose_mul,← hY,
    Matrix.transpose_transpose,h]

omit [Fintype J] in
theorem factor_slots {d : ℕ} (X : Matrix ι J K)
    (hX : ∀ j, (univ.filter fun i => X i j ≠ 0).card ≤ d) :
    ∃ U V : ι → J → Fin d → K, ∀ i i' a,
      (∑ t, U i a t * V i' a t) = if i = i' then X i a else 0 := by
  let S (a : J) := univ.filter fun i => X i a ≠ 0
  have hex (a : J) : Nonempty (↥(S a) ↪ Fin d) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_fin]
    exact hX a
  let e (a : J) := (hex a).some
  let U := fun (i : ι) (a : J) (t : Fin d) =>
    if h : i ∈ S a then if e a ⟨i,h⟩ = t then X i a else 0 else 0
  let V := fun (i : ι) (a : J) (t : Fin d) =>
    if h : i ∈ S a then if e a ⟨i,h⟩ = t then (1:K) else 0 else 0
  refine ⟨U,V,?_⟩
  intro i i' a
  by_cases hi : i ∈ S a
  · simp only [U,hi]
    by_cases he : i = i'
    · subst i'
      simp [V,hi]
    · by_cases hj : i' ∈ S a
      · simp [V,hj,he]
      · simp [V,hj,he]
  · have hz : X i a = 0 := by simpa [S] using hi
    simp [U,hi,hz]

#print axioms two_sided_factor
#print axioms factor_slots
end
end RectangleRigidity
