import MatrixRigidity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Finite rectangle formulas over characteristic three. Choose each coefficient
vector by averaging over its possible values after the previous choices are fixed.
The procedure never needs independence of errors at different gates.
-/
namespace RectangleRigidity.Formula

noncomputable section
open scoped Classical
abbrev F := ZMod 3
abbrev Tab (ι : Type) := Matrix ι ι F
variable {ι : Type} {s r u : ℕ}

def Sep (r : ℕ) (M : Tab ι) : Prop :=
  ∃ f g : Fin r → ι → F, ∀ x y, M x y = ∑ j, f j x * g j y

theorem Sep.rank [Fintype ι] {M : Tab ι} (h : Sep r M) : M.rank ≤ r := by
  obtain ⟨f,g,he⟩ := h
  let A := Matrix.of fun x j => f j x
  let B := Matrix.of g
  have heq : M = A * B := by
    ext x y
    simpa only [A, B, Matrix.mul_apply, Matrix.of_apply] using he x y
  rw [heq]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)

private theorem sep_index {α : Type} [Fintype α] (hc : Fintype.card α = r)
    (M : Tab ι) (f g : α → ι → F) (h : ∀ x y, M x y = ∑ i, f i x * g i y) :
    Sep r M := by
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => f (e.symm i), fun i => g (e.symm i), ?_⟩
  intro x y
  rw [h]
  exact (e.symm.sum_comp (fun i => f i x * g i y)).symm

def flip (b : Bool) (M : Tab ι) : Tab ι :=
  Matrix.of fun x y => if b then 1 - M x y else M x y

theorem Sep.flip_rank {M : Tab ι} (h : Sep r M) (b : Bool) :
    Sep (r + 1) (flip b M) := by
  obtain ⟨f,g,he⟩ := h
  refine ⟨Fin.cons (fun _ => if b then 1 else 0)
                 (fun j x => if b then - f j x else f j x),
          Fin.cons (fun _ => 1) g, ?_⟩
  intro x y
  rw [Fin.sum_univ_succ]
  cases b <;> simp [flip, he, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

def entryMul (A B : Tab ι) : Tab ι := Matrix.of fun x y => A x y * B x y

theorem Sep.entry {A B : Tab ι} (ha : Sep r A) (hb : Sep u B) :
    Sep (r*u) (entryMul A B) := by
  obtain ⟨f,g,he⟩ := ha
  obtain ⟨p,q,hb'⟩ := hb
  apply sep_index (α := Fin r × Fin u) (by simp) _
    (fun i x => f i.1 x * p i.2 x) (fun i y => g i.1 y * q i.2 y)
  intro x y
  simp only [entryMul, Matrix.of_apply, he, hb', Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Fintype.sum_congr _ _ (fun i => Fintype.sum_congr _ _ (fun j => by ring))

abbrev Coeff (s : ℕ) := Fin s → F

def dot (v z : Coeff s) := ∑ i, v i * z i

def mix (f : Fin s → Tab ι) (v : Coeff s) : Tab ι :=
  Matrix.of fun x y => dot v (fun i => f i x y)

theorem sep_mix {f : Fin s → Tab ι} (h : ∀ i, Sep r (f i)) (v : Coeff s) :
    Sep (s*r) (mix f v) := by
  unfold Sep at h
  choose p q h using h
  apply sep_index (α := Fin s × Fin r) (by simp) _
    (fun i x => v i.1 * p i.1 i.2 x) (fun i y => q i.1 i.2 y)
  intro x y
  simp only [mix, Matrix.of_apply, dot, h, Fintype.sum_prod_type, Finset.mul_sum,
    mul_assoc]

def bad (z : F) : ℕ := if z = 0 then 1 else 0

private theorem ternary : ∀ x y : F, y ≠ 0 →
    bad x + bad (x + y) + bad (x + y + y) = 1 := by decide

private theorem shift_dot (z v : Coeff s) (j : Fin s) :
    dot (v + Pi.single j 1) z = dot v z + z j := by
  simp [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul]

/-- The exact count behind one random dot-product test. -/
theorem hash_count (z : Coeff s) (hz : ¬∀ i, z i = 0) :
    3 * ∑ v : Coeff s, bad (dot v z) = Fintype.card (Coeff s) := by
  push Not at hz
  obtain ⟨j,hj⟩ := hz
  let e : Equiv.Perm (Coeff s) := Equiv.addRight (Pi.single j 1)
  let g := fun v : Coeff s => bad (dot v z)
  have he : ∀ v, dot (e v) z = dot v z + z j := fun v => shift_dot z v j
  have hall : ∑ v, (g v + g (e v) + g (e (e v))) = Fintype.card (Coeff s) := by
    have hh : ∀ v, g v + g (e v) + g (e (e v)) = 1 := by
      intro v
      simp only [g, he]
      exact ternary _ _ hj
    simp [hh]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp e g,
      Equiv.sum_comp e (fun v => g (e v)), Equiv.sum_comp e g] at hall
  change 3 * ∑ v : Coeff s, g v = _
  omega

def mis (x y : F) : ℕ := if x ≠ y then 1 else 0

private theorem mis_mul : ∀ a b : F,
    mis 0 (a * (1 - b*b)) = mis 0 a * bad b := by decide

def allZero (f : Fin s → Tab ι) : Tab ι :=
  Matrix.of fun x y => if ∀ i, f i x y = 0 then 1 else 0

def step (f : Fin s → Tab ι) (D : Tab ι) (v : Coeff s) :=
  entryMul D (flip true (entryMul (mix f v) (mix f v)))

def ExactZero (f : Fin s → Tab ι) (D : Tab ι) : Prop :=
  ∀ x y, (∀ i, f i x y = 0) → D x y = 1

private theorem step_exact {f : Fin s → Tab ι} {D : Tab ι} (hd : ExactZero f D)
    (v : Coeff s) : ExactZero f (step f D v) := by
  intro x y hx
  simp [step, entryMul, flip, mix, dot, hx, hd x y hx]

private theorem count_step {f : Fin s → Tab ι} {D : Tab ι} (hd : ExactZero f D)
    (x y : ι) :
    3 * ∑ v : Coeff s, mis (allZero f x y) (step f D v x y) =
      ∑ _v : Coeff s, mis (allZero f x y) (D x y) := by
  by_cases hx : ∀ i, f i x y = 0
  · have h : ∀ v, step f D v x y = 1 := fun v => step_exact hd v x y hx
    simp [h, hd x y hx, allZero, hx, mis]
  simp only [allZero, Matrix.of_apply, hx, ite_false, step, entryMul, flip, mix,
    ite_true, mis_mul]
  rw [← Finset.mul_sum, mul_left_comm, hash_count (fun i => f i x y) hx]
  simp [mul_comm]

variable [Fintype ι]

private theorem edits_eq (A B : Tab ι) :
    edits A B = ∑ x, ∑ y, mis (A x y) (B x y) := by
  simp only [edits, Finset.card_filter, mis]
  exact Fintype.sum_congr _ _ (fun x => Fintype.sum_congr _ _ (fun y => by
    by_cases h : A x y = B x y <;> simp [h]))

private theorem select_step {f : Fin s → Tab ι} {D : Tab ι} (hd : ExactZero f D) :
    ∃ v : Coeff s, 3 * edits (allZero f) (step f D v) ≤ edits (allZero f) D := by
  have hav : (∑ v : Coeff s, 3 * edits (allZero f) (step f D v)) =
      ∑ _v : Coeff s, edits (allZero f) D := by
    simp only [edits_eq, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun (_ : Coeff s) x =>
      ∑ y, mis (allZero f x y) (D x y))]
    apply Fintype.sum_congr
    intro x
    rw [Finset.sum_comm, Finset.sum_comm (f := fun (_ : Coeff s) y =>
      mis (allZero f x y) (D x y))]
    exact Fintype.sum_congr _ _ (fun y => by
      rw [← Finset.mul_sum]
      exact count_step hd x y)
  obtain ⟨v,_,hv⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hav.le
  exact ⟨v,hv⟩

/-- A single zero test. The rank is given by an explicit factorization
    and the deterministic choice loses at most a 3^(-t) fraction of inputs. -/
theorem approximate_zero {f : Fin s → Tab ι} (hf : ∀ i, Sep r (f i)) (t : ℕ) :
    ∃ D, ExactZero f D ∧ Sep (((s*r)^2+1)^t) D ∧
      3^t * edits (allZero f) D ≤ Fintype.card ι ^ 2 := by
  induction t with
  | zero =>
    let J : Tab ι := Matrix.of fun _ _ => 1
    refine ⟨J, fun _ _ _ => rfl, ?_, ?_⟩
    · rw [pow_zero]
      exact ⟨fun _ _ => 1, fun _ _ => 1, by simp [J]⟩
    · rw [pow_zero, one_mul, edits_eq]
      calc
        _ ≤ ∑ _x : ι, ∑ _y : ι, (1:ℕ) := Finset.sum_le_sum (fun x _ =>
            Finset.sum_le_sum (fun y _ => by unfold mis; split <;> simp))
        _ = _ := by simp [pow_two]
  | succ t ih =>
    obtain ⟨D,hd,hsep,he⟩ := ih
    obtain ⟨v,hv⟩ := select_step hd
    have hm := sep_mix hf v
    refine ⟨step f D v, step_exact hd v, ?_, ?_⟩
    · rw [pow_succ, pow_two]
      rw [pow_two] at hsep
      exact hsep.entry ((hm.entry hm).flip_rank true)
    · rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ hv).trans he

/-- A single gate. False gives OR and true gives AND. -/
def gate (b : Bool) (f : Fin s → Tab ι) : Tab ι :=
  flip (!b) (allZero (fun i => flip b (f i)))

private theorem edits_flip (A B : Tab ι) (b : Bool) :
    edits (flip b A) (flip b B) = edits A B := by
  have hp : ∀ (a c : F), ∀ z : Bool,
      mis (if z then 1-a else a) (if z then 1-c else c) = mis a c := by decide
  simp only [edits_eq, flip, Matrix.of_apply, hp]

private theorem mis_tri : ∀ a b c : F, mis a c ≤ mis a b + mis b c := by decide

private theorem edits_tri (A B C : Tab ι) :
    edits A C ≤ edits A B + edits B C := by
  simp only [edits_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => mis_tri _ _ _))

private theorem gate_stable (f g : Fin s → Tab ι) (b : Bool) :
    edits (gate b f) (gate b g) ≤ ∑ i, edits (f i) (g i) := by
  rw [gate, gate, edits_flip]
  simp only [edits_eq]
  rw [Finset.sum_comm (f := fun i x => ∑ y, mis (f i x y) (g i x y))]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_comm (f := fun i y => mis (f i x y) (g i x y))]
  apply Finset.sum_le_sum
  intro y _
  by_cases hall : ∀ i, f i x y = g i x y
  · have hh : allZero (fun i => flip b (f i)) x y =
        allZero (fun i => flip b (g i)) x y := by
      simp only [allZero, flip, Matrix.of_apply, hall]
      split <;> simp_all
    rw [hh]
    simp [mis]
  push Not at hall
  obtain ⟨j,hj⟩ := hall
  have he : 1 ≤ ∑ i, mis (f i x y) (g i x y) := by
    have : mis (f j x y) (g j x y) ≤ ∑ i, mis (f i x y) (g i x y) :=
      Finset.single_le_sum (f := fun i => mis (f i x y) (g i x y))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simpa [mis,hj] using this
  exact le_trans (by unfold mis; split <;> simp) he

def cost (s t : ℕ) : ℕ → ℕ
  | 0 => 2
  | h + 1 => ((s*(cost s t h + 1))^2+1)^t + 1

def gates (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => s * gates s h + 1

/-- A full fan-in-s tree. A rectangle or its complement is available at
    each leaf. Gate polarities may vary between nodes on the same level. -/
inductive Computes (ι : Type) (s : ℕ) : ℕ → Tab ι → Prop
  | leaf (p q : ι → Bool) (b : Bool) : Computes ι s 0
      (flip b (Matrix.of fun x y => (if p x then 1 else 0) * (if q y then 1 else 0)))
  | branch {h : ℕ} (b : Bool) (f : Fin s → Tab ι)
      (hchild : ∀ i, Computes ι s h (f i)) : Computes ι s (h+1) (gate b f)

/-- Rank and error for the full deterministic approximation. -/
theorem approximate {h : ℕ} {M : Tab ι} (hform : Computes ι s h M) (t : ℕ) :
    ∃ D, Sep (cost s t h) D ∧
      3^t * edits M D ≤ gates s h * Fintype.card ι ^ 2 := by
  induction hform with
  | leaf p q b =>
    let G : Tab ι := Matrix.of fun x y =>
      (if p x then 1 else 0) * (if q y then 1 else 0)
    have hg : Sep 1 G := by
      refine ⟨fun _ x => if p x then 1 else 0, fun _ y => if q y then 1 else 0, ?_⟩
      simp [G]
    refine ⟨_, hg.flip_rank b, ?_⟩
    change 3^t * edits (flip b G) (flip b G) ≤ _
    simp [edits_eq, mis]
  | @branch h b f hchild ih =>
    choose g hg herr using ih
    obtain ⟨D,_,hd,hlocal⟩ := approximate_zero (fun i => (hg i).flip_rank b) t
    refine ⟨_,hd.flip_rank (!b),?_⟩
    have hlocal' : 3^t * edits (gate b g) (flip (!b) D) ≤ Fintype.card ι ^ 2 := by
      rw [gate, edits_flip]
      exact hlocal
    calc
      _ ≤ 3^t * (edits (gate b f) (gate b g) + edits (gate b g) (flip (!b) D)) :=
        Nat.mul_le_mul_left _ (edits_tri _ _ _)
      _ ≤ 3^t * (∑ i, edits (f i) (g i)) + Fintype.card ι ^ 2 := by
        rw [Nat.mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (gate_stable f g b)) hlocal'
      _ ≤ (∑ _i : Fin s, gates s h * Fintype.card ι ^ 2) + Fintype.card ι ^ 2 := by
        rw [Finset.mul_sum]
        exact Nat.add_le_add_right (Finset.sum_le_sum (fun i _ => herr i)) _
      _ = _ := by simp [gates, add_mul, mul_assoc]

#print axioms approximate

variable {n h t : ℕ}

/-- Finite separation using only the bit-matrix rigidity inequality. -/
theorem no_formula
    (hrig : ∀ A : Tab (Bits n), (A.rank : ℝ) + 1 ≤ (2:ℝ) ^ (Real.sqrt n) →
      4^n < 512 * edits (bitIP n F) A)
    (he : 512 * gates s h ≤ 3^t)
    (hr : (cost s t h : ℝ) + 1 ≤ (2:ℝ) ^ (Real.sqrt n)) :
    ¬Computes (Bits n) s h (bitIP n F) := by
  intro hform
  obtain ⟨A, hA, herr⟩ := approximate hform t
  have hm : (A.rank : ℝ) + 1 ≤ (2:ℝ) ^ (Real.sqrt n) := by
    apply le_trans _ hr
    exact_mod_cast Nat.add_le_add_right hA.rank 1
  have hc : Fintype.card (Bits n) ^ 2 = 4^n := by
    simp [Bits, ZMod.card]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [hc] at herr
  have contra := hrig A hm
  have hh := Nat.mul_le_mul_left 512 herr
  have hh' := Nat.mul_le_mul_right (4^n) he
  have hlt := Nat.mul_lt_mul_of_pos_left contra (show 0 < 3^t by positivity)
  exact (not_lt_of_ge ((show 3^t * (512 * edits (bitIP n F) A) ≤
      512 * gates s h * 4^n by linarith only [hh]).trans hh')) hlt

#print axioms no_formula

private theorem gates_bound {b : ℕ} (hs : s ≤ 2^b) (h : ℕ) :
    gates s h + 1 ≤ 2^((b+1)*h) := by
  induction h with
  | zero => simp [gates]
  | succ h ih =>
    rw [gates, Nat.mul_succ, pow_add, pow_succ]
    have h1 := Nat.mul_le_mul hs ih
    have h2 : 1 ≤ 2^b := Nat.one_le_pow b 2 (by decide)
    nlinarith

private theorem pow2_extend (x a : ℕ) (h : x ≤ 2^a) : x + 1 ≤ 2^(a+1) := by
  rw [pow_succ]
  have : 1 ≤ 2^a := Nat.one_le_pow a 2 (by decide)
  omega

private theorem cost_bound (ht : 1 ≤ t) (hs : s ≤ 2^t) (h : ℕ) :
    cost s t h + 1 ≤ 2^((8*t)^(h+1)) := by
  induction h with
  | zero =>
    simp only [cost, zero_add, pow_one]
    exact le_trans (by decide : 2+1 ≤ 2^2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  | succ h ih =>
    let R := (8*t)^(h+1)
    have htR : t ≤ R := by
      exact le_trans (by omega : t ≤ 8*t)
        (Nat.le_self_pow (by omega) _)
    have hdot : s * (cost s t h + 1) ≤ 2^(t+R) := by
      rw [pow_add]
      exact Nat.mul_le_mul hs ih
    have hsq : (s*(cost s t h + 1))^2 ≤ 2^((t+R)*2) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hdot 2
    have hprod : ((s*(cost s t h + 1))^2+1)^t ≤ 2^(((t+R)*2+1)*t) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (pow2_extend _ _ hsq) t
    rw [cost]
    refine le_trans (pow2_extend _ _ (pow2_extend _ _ hprod))
      (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
    rw [pow_succ (8*t) (h+1)]
    change _ ≤ R * (8*t)
    nlinarith [Nat.mul_le_mul_right t htR]

open Filter

private theorem eventually_power (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, n ^ d ≤ 2 ^ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ) < 2)
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  have h : (n:ℝ)^d / (2:ℝ)^n < 1 := hn
  rw [div_lt_iff₀ (by positivity), one_mul] at h
  exact_mod_cast h.le

theorem separation_of_rigidity (c h : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∀ A : Tab (Bits n), (A.rank : ℝ) + 1 ≤ (2:ℝ) ^ (Real.sqrt n) →
        4^n < 512 * edits (bitIP n F) A) →
      ∀ s : ℕ, s ≤ 2^((Nat.log 2 n)^c) →
        ¬Computes (Bits n) s h (bitIP n F) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (eventually_power ((c+1)*(h+1)*2))
  let L := max k (8*(14+2*h))
  filter_upwards [eventually_ge_atTop (2^L)] with n hn
  intro hrig s hs
  let x := Nat.log 2 n
  have hL : L ≤ x := by
    have ha := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by decide : 1 < 2)] at ha
  have hx : 8*(14+2*h) ≤ x := (le_max_right _ _).trans hL
  have hx' : 1 ≤ x := by omega
  let b := x^c
  let t := (14+2*h)*b
  have hb : 1 ≤ b := Nat.one_le_pow c x hx'
  have hbt : 9 + (b+1)*h ≤ t := by
    unfold t
    nlinarith
  have hb' : b ≤ t := by
    unfold t
    nlinarith
  have hs' : s ≤ 2^t := hs.trans (Nat.pow_le_pow_right (by decide) hb')
  apply no_formula (t := t) hrig
  · calc
      512 * gates s h ≤ 2^9 * 2^((b+1)*h) := by
        exact Nat.mul_le_mul (by decide) (le_trans (Nat.le_succ _) (gates_bound hs h))
      _ ≤ 2^t := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hbt
      _ ≤ 3^t := Nat.pow_le_pow_left (by decide) _
  · have ht : 8*t ≤ x^(c+1) := by
      rw [pow_succ, mul_comm (x^c)]
      change 8 * ((14+2*h)*b) ≤ x*b
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right b hx
    have hp : ((8*t)^(h+1))^2 ≤ n := by
      have hn' : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hn)
      calc
        _ ≤ ((x^(c+1))^(h+1))^2 := by
          exact Nat.pow_le_pow_left (Nat.pow_le_pow_left ht _) _
        _ ≤ 2^x := by
          rw [← pow_mul, ← pow_mul, ← mul_assoc]
          exact hk x ((le_max_left _ _).trans hL)
        _ ≤ n := Nat.pow_log_le_self _ hn'
    have hbound : (((8*t)^(h+1):ℕ):ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hp)
    calc
      _ ≤ ((2^((8*t)^(h+1)):ℕ):ℝ) := by
        exact_mod_cast cost_bound (hb.trans hb') hs' h
      _ ≤ (2:ℝ) ^ (Real.sqrt n) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hbound

/-- Rectangle-formula version of the two-party communication hierarchy.
    Quasipolynomial fan-in, constant depth. Shorter nonempty gates can be
    padded by duplicating a child, and unary identities fill shorter paths. -/
def InPH (M : (n : ℕ) → Tab (Bits n)) : Prop :=
  ∃ c h : ℕ, ∀ᶠ n : ℕ in atTop, ∃ s, s ≤ 2^((Nat.log 2 n)^c) ∧
    Computes (Bits n) s h (M n)

theorem IP_not_in_PH
    (rigid : ∀ᶠ n : ℕ in atTop, ∀ A : Tab (Bits n),
      (A.rank : ℝ) + 1 ≤ (2:ℝ) ^ Real.sqrt n →
      4^n < 512 * edits (bitIP n F) A) :
    ¬InPH (fun n => bitIP n F) := by
  rintro ⟨c,h,H⟩
  obtain ⟨n,hrig,hsep,s,hs,hcomp⟩ := (rigid.and ((separation_of_rigidity c h).and H)).exists
  exact hsep hrig s hs hcomp

#print axioms IP_not_in_PH

end
end RectangleRigidity.Formula
