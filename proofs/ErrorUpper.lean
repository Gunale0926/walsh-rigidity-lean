import ErrorLower

/-! From sparse parity polynomials to the two-sided rank bound of Theorem 1.5. -/
namespace RectangleRigidity.ErrorUpper
open Filter Formula Real
noncomputable section

variable {n : ℕ}
abbrev Coordinate := ZMod 2 × ZMod 2
def overlap (z : Coordinate) : Bool := decide (z.1 * z.2 ≠ 0)
abbrev Sample (n : ℕ) := Fin n → Coordinate

def eval (s : Finset (Finset (Fin n))) (c : Finset (Fin n) → F) (z : Sample n) : F :=
  ∑ S ∈ s, c S * ∏ i ∈ S, if overlap (z i) then (1:F) else 0

def target (z : Sample n) : F := ∏ i, if overlap (z i) then (-1:F) else 1

/-- The sparse parity approximation restricted to a uniform pair of bits at each coordinate. -/
def PairApprox : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {d : ℝ}, 1 ≤ d →
    ∃ (s : Finset (Finset (Fin n))) (c : Finset (Fin n) → F),
      (s.card : ℝ) ≤ (2:ℝ) ^ (4096 * √((n:ℝ) * d)) ∧
      (∀ S ∈ s, (S.card : ℝ) ≤ 4096 * √((n:ℝ) * d)) ∧
      ((Finset.univ.filter fun z : Sample n => eval s c z ≠ target z).card : ℝ) ≤
        (Fintype.card (Sample n) : ℝ) * (2:ℝ)^(-d)

def zip : (Bits n × Bits n) ≃ Sample n where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def sign (x : ZMod 2) : F := if x = 0 then 1 else -1

private theorem prod_sign (x y : Bits n) (S : Finset (Fin n)) :
    (∏ i ∈ S, if overlap (x i,y i) then (-1:F) else 1) = sign (∑ i ∈ S, x i * y i) := by
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    exact (show ∀ a b u : ZMod 2,
      (if overlap (a,b) then (-1:F) else 1) * sign u = sign (a*b+u) by decide) _ _ _

theorem target_walsh (x y : Bits n) : target (zip (x,y)) = walsh n F x y :=
  prod_sign x y Finset.univ

def approxMatrix (s : Finset (Finset (Fin n))) (c : Finset (Fin n) → F) :
    Tab (Bits n) := Matrix.of fun x y => eval s c (zip (x,y))

private def mon (S : Finset (Fin n)) (x : Bits n) : F :=
  ∏ i ∈ S, if x i = 0 then (0:F) else 1

/-- Each monomial on the overlaps is a product of a row and a column function. -/
theorem approx_rank (s : Finset (Finset (Fin n))) (c : Finset (Fin n) → F) :
    (approxMatrix s c).rank ≤ s.card := by
  let L : Matrix (Bits n) s F := Matrix.of fun x S => c S * mon S x
  let R : Matrix s (Bits n) F := Matrix.of fun S y => mon S y
  have he : approxMatrix s c = L * R := by
    ext x y
    rw [Matrix.mul_apply]
    change (∑ S ∈ s, c S * ∏ i ∈ S, if overlap (x i,y i) then (1:F) else 0) =
      ∑ S : s, c S * mon S x * mon S y
    rw [← Finset.sum_attach]
    apply Finset.sum_congr (by simp)
    intro S _
    rw [mul_assoc, mon, mon, ← Finset.prod_mul_distrib]
    apply congrArg (c S * ·)
    apply Finset.prod_congr rfl
    intro i _
    exact (show ∀ a b : ZMod 2,
      (if overlap (a,b) then (1:F) else 0) =
        (if a = 0 then (0:F) else 1) * (if b = 0 then (0:F) else 1) by decide) _ _
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

theorem approx_edits (s : Finset (Finset (Fin n))) (c : Finset (Fin n) → F) :
    edits (walsh n F) (approxMatrix s c) =
      (Finset.univ.filter fun z : Sample n => eval s c z ≠ target z).card := by
  let f (z : Sample n) : ℕ := if eval s c z ≠ target z then 1 else 0
  have he := Equiv.sum_comp zip f
  rw [Fintype.sum_prod_type] at he
  rw [Finset.card_filter]
  apply Eq.trans _ he
  unfold edits
  apply Fintype.sum_congr
  intro x
  rw [Finset.card_filter]
  apply Fintype.sum_congr
  intro y
  simp only [f, target_walsh, approxMatrix, Matrix.of_apply]
  exact ite_cond_congr (propext ne_comm)

/-- The minimum is over the ordinary ranks of all matrices in the error budget. -/
def minRank (n : ℕ) (ε : ℝ) : ℕ :=
  sInf {r : ℕ | ∃ A : Matrix (Bits n) (Bits n) (ZMod 3),
    (edits (walsh n (ZMod 3)) A : ℝ) ≤ ε * (4:ℝ)^n ∧ A.rank = r}

theorem minRank_le {ε : ℝ} (A : Tab (Bits n))
    (he : (edits (walsh n F) A : ℝ) ≤ ε * (4:ℝ)^n) : minRank n ε ≤ A.rank :=
  Nat.sInf_le ⟨A,he,rfl⟩

private theorem exact_budget (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (edits (walsh n F) (walsh n F) : ℝ) ≤ ε * (4:ℝ)^n := by
  simp [edits]
  positivity

theorem minRank_spec (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Tab (Bits n), (edits (walsh n F) A : ℝ) ≤ ε * (4:ℝ)^n ∧
      A.rank = minRank n ε := by
  let s : Set ℕ := {r | ∃ A : Tab (Bits n),
    (edits (walsh n F) A : ℝ) ≤ ε * (4:ℝ)^n ∧ A.rank = r}
  exact Nat.sInf_mem (show s.Nonempty from ⟨_, walsh n F, exact_budget n hε, rfl⟩)

private theorem log_rank_bound {r : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hr : (r : ℝ) ≤ (2:ℝ)^b) : Real.logb 2 r ≤ b := by
  by_cases hz : r = 0
  · simpa [hz] using hb
  exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast Nat.pos_of_ne_zero hz : 0 < (r:ℝ))).mpr hr

/-- Bound the minimum separately by the exact matrix and by the sparse approximation. -/
theorem rank_upper (h : PairApprox) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    logb 2 (minRank n ε) ≤ 4096 * min (n:ℝ) (√(n * logb 2 (1/ε))) := by
  have hd : 1 ≤ logb 2 (1/ε) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
    rw [Real.rpow_one, le_div_iff₀ hε]
    linarith
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4096)]
  apply le_min
  · have hr : minRank n ε ≤ 2^n :=
      (minRank_le _ (exact_budget n hε)).trans
        ((walsh n F).rank_le_card_width.trans (by simp [Bits, ZMod.card]))
    have hr' : (minRank n ε : ℝ) ≤ (2:ℝ)^(n:ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hr
    exact (log_rank_bound (Nat.cast_nonneg _) hr').trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · obtain ⟨s,c,hs,_,he⟩ := h hn hd
    have hcard : (Fintype.card (Sample n) : ℝ) = (4:ℝ)^n := by
      simp [Sample, Coordinate]
    have hp : (2:ℝ)^(-logb 2 (1/ε)) = ε := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity), one_div, inv_inv]
    rw [hcard, hp, mul_comm ((4:ℝ)^n), ← approx_edits] at he
    apply log_rank_bound (by positivity)
    apply le_trans _ hs
    exact_mod_cast (minRank_le _ he).trans (approx_rank s c)

/-- Uniform two-sided bounds for the least rank at error ε in Theorem 1.5. -/
theorem rank_vs_error (h : PairApprox) {ε₀ : ℝ} (_h₀ : 0 < ε₀) (h₁ : ε₀ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c * min (n:ℝ) (√(n * logb 2 (1/ε))) ≤ logb 2 (minRank n ε) ∧
      logb 2 (minRank n ε) ≤ 4096 * min (n:ℝ) (√(n * logb 2 (1/ε))) := by
  obtain ⟨c,hc,hl⟩ := ErrorLower.rank_lower h₁
  refine ⟨c,hc,?_⟩
  filter_upwards [hl, eventually_gt_atTop 0] with n hlow hn
  intro ε hε hε'
  obtain ⟨A,hA,hr⟩ := minRank_spec n hε
  refine ⟨?_, rank_upper h hn hε (hε'.trans h₁.le)⟩
  rw [← hr]
  exact hlow ε hε hε' A hA

#print axioms approx_rank
#print axioms approx_edits
#print axioms minRank_spec
#print axioms rank_upper
#print axioms rank_vs_error

end
end RectangleRigidity.ErrorUpper
