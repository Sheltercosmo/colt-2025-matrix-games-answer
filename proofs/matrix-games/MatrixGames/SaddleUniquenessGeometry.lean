import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic uniqueness of mixed strategies in finite real zero-sum games. -/
namespace GameUniqueness

open scoped BigOperators

variable {R C : Type*} [Fintype R] [Fintype C]

def IsStrategy (p : R → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

def rowPay (A : R → C → ℝ) (q : C → ℝ) (i : R) : ℝ := ∑ j, A i j * q j

def colPay (A : R → C → ℝ) (p : R → ℝ) (j : C) : ℝ := ∑ i, p i * A i j

def RowOptimalAt (A : R → C → ℝ) (v : ℝ) (p : R → ℝ) : Prop :=
  IsStrategy p ∧ ∀ j, v ≤ colPay A p j

def ColOptimalAt (A : R → C → ℝ) (v : ℝ) (q : C → ℝ) : Prop :=
  IsStrategy q ∧ ∀ i, rowPay A q i ≤ v

def BothUniqueAt (A : R → C → ℝ) (v : ℝ) : Prop :=
  (∃! p, RowOptimalAt A v p) ∧ ∃! q, ColOptimalAt A v q

noncomputable def support (p : R → ℝ) : Finset R :=
  Finset.univ.filter (fun i => 0 < p i)

noncomputable def tightRows (A : R → C → ℝ) (v : ℝ) (q : C → ℝ) : Finset R :=
  Finset.univ.filter (fun i => rowPay A q i = v)

noncomputable def tightCols (A : R → C → ℝ) (v : ℝ) (p : R → ℝ) : Finset C :=
  Finset.univ.filter (fun j => colPay A p j = v)

theorem expectedPay_comm (A : R → C → ℝ) (p : R → ℝ) (q : C → ℝ) :
    (∑ i, p i * rowPay A q i) = ∑ j, colPay A p j * q j := by
  simp only [rowPay, colPay, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- A row guarantee cannot exceed any column guarantee, even if the
strategies and their two proposed game values came from different pairs. -/
theorem weak_duality {A : R → C → ℝ} {p : R → ℝ} {q : C → ℝ} {u v : ℝ}
    (hp : RowOptimalAt A u p) (hq : ColOptimalAt A v q) : u ≤ v := calc
  u = ∑ j, u * q j := by rw [← Finset.mul_sum, hq.1.2, mul_one]
  _ ≤ ∑ j, colPay A p j * q j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hp.2 j) (hq.1.1 j)
  _ = ∑ i, p i * rowPay A q i := (expectedPay_comm A p q).symm
  _ ≤ ∑ i, p i * v :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq.2 i) (hp.1.1 i)
  _ = v := by rw [← Finset.sum_mul, hp.1.2, one_mul]

theorem saddle_value_unique {A : R → C → ℝ} {p p' : R → ℝ} {q q' : C → ℝ} {u v : ℝ}
    (hp : RowOptimalAt A u p) (hq : ColOptimalAt A u q)
    (hp' : RowOptimalAt A v p') (hq' : ColOptimalAt A v q') : u = v :=
  le_antisymm (weak_duality hp hq') (weak_duality hp' hq)

theorem complementary_slackness {A : R → C → ℝ} {v : ℝ} {p : R → ℝ} {q : C → ℝ}
    (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q) :
    support p ⊆ tightRows A v q ∧ support q ⊆ tightCols A v p := by
  classical
  have upper : (∑ i, p i * rowPay A q i) ≤ v := calc
    _ ≤ ∑ i, p i * v := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq.2 i) (hp.1.1 i)
    _ = v := by rw [← Finset.sum_mul, hp.1.2, one_mul]
  have lower : v ≤ ∑ j, colPay A p j * q j := calc
    v = ∑ j, v * q j := by rw [← Finset.mul_sum, hq.1.2, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hp.2 j) (hq.1.1 j)
  have value_eq := expectedPay_comm A p q
  have hr : (∑ i, p i * (v - rowPay A q i)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hp.1.2, one_mul]
    linarith
  have hc : (∑ j, (colPay A p j - v) * q j) = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hq.1.2, mul_one]
    linarith
  constructor
  · intro i hi
    have hi' : 0 < p i := (Finset.mem_filter.mp hi).2
    have hbound : p i * (v - rowPay A q i) ≤ ∑ k, p k * (v - rowPay A q k) :=
      Finset.single_le_sum (fun k _ => mul_nonneg (hp.1.1 k) (sub_nonneg.mpr (hq.2 k)))
        (Finset.mem_univ i)
    rw [hr] at hbound
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, le_antisymm (hq.2 i) ?_⟩
    by_contra! hh
    exact (not_lt_of_ge hbound) (mul_pos hi' (sub_pos.mpr hh))
  · intro j hj
    have hj' : 0 < q j := (Finset.mem_filter.mp hj).2
    have hbound : (colPay A p j - v) * q j ≤ ∑ k, (colPay A p k - v) * q k :=
      Finset.single_le_sum (fun k _ => mul_nonneg (sub_nonneg.mpr (hp.2 k)) (hq.1.1 k))
        (Finset.mem_univ j)
    rw [hc] at hbound
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, le_antisymm ?_ (hp.2 j)⟩
    by_contra! hh
    exact (not_lt_of_ge hbound) (mul_pos (sub_pos.mpr hh) hj')

/-- An extreme point: a segment to any different feasible point cannot be
extended a positive distance beyond this endpoint while remaining feasible. -/
def IsVertex {ι : Type*} (feasible : (ι → ℝ) → Prop) (x : ι → ℝ) : Prop :=
  feasible x ∧ ∀ (y : ι → ℝ) (t : ℝ), feasible y → 0 < t →
    feasible (fun i => x i + t * (x i - y i)) → y = x

private theorem commonStep {ι : Type*} (s : Finset ι) (P : ι → ℝ → Prop)
    (h : ∀ i ∈ s, ∃ d : ℝ, 0 < d ∧ ∀ t, 0 ≤ t → t ≤ d → P i t) :
    ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, ∀ t, 0 ≤ t → t ≤ d → P i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d, hd, Hd⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨e, he, He⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min d e, lt_min hd he, ?_⟩
    intro i hi t ht htd
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      exact Hd t ht (htd.trans (min_le_left _ _))
    · exact He i hi t ht (htd.trans (min_le_right _ _))

private theorem affineStep (a b : ℝ) (ha : 0 ≤ a) (hz : a = 0 → b = 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, 0 ≤ t → t ≤ d → 0 ≤ a + t * b := by
  by_cases hb : 0 ≤ b
  · exact ⟨1, zero_lt_one, fun t ht _ => add_nonneg ha (mul_nonneg ht hb)⟩
  · have hb' : 0 < -b := neg_pos.mpr (lt_of_not_ge hb)
    have ha' : 0 < a := lt_of_le_of_ne ha (fun he => hb (le_of_eq (hz he.symm).symm))
    refine ⟨a / (-b), div_pos ha' hb', ?_⟩
    intro t _ ht
    have := (le_div_iff₀ hb').mp ht
    linarith

omit [Fintype R] in
theorem rowPay_extension (A : R → C → ℝ) (q z : C → ℝ) (t : ℝ) (i : R) :
    rowPay A (fun j => q j + t * (q j - z j)) i =
      rowPay A q i + t * (rowPay A q i - rowPay A z i) := by
  unfold rowPay
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- At an optimal vertex, the zero coordinates and all binding payoff
equations uniquely determine the strategy among feasible optimizers. -/
theorem col_vertex_determined {A : R → C → ℝ} {v : ℝ} {q z : C → ℝ}
    (hv : IsVertex (ColOptimalAt A v) q) (hz : ColOptimalAt A v z)
    (hs : support z ⊆ support q) (ht : tightRows A v q ⊆ tightRows A v z) : z = q := by
  classical
  obtain ⟨d, hd, Hd⟩ := commonStep (Finset.univ : Finset C)
      (fun j t => 0 ≤ q j + t * (q j - z j)) (by
    intro j _
    apply affineStep _ _ (hv.1.1.1 j)
    intro hq
    have hzero : z j = 0 := by
      apply le_antisymm _ (hz.1.1 j)
      by_contra! hpos
      have : j ∈ support z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      have hqpos := (Finset.mem_filter.mp (hs this)).2
      exact (ne_of_gt hqpos) hq
    rw [hq, hzero, sub_self])
  obtain ⟨e, he, He⟩ := commonStep (Finset.univ : Finset R)
      (fun i t => 0 ≤ (v - rowPay A q i) + t * (rowPay A z i - rowPay A q i)) (by
    intro i _
    apply affineStep _ _ (sub_nonneg.mpr (hv.1.2 i))
    intro hh
    have hi : i ∈ tightRows A v q := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (sub_eq_zero.mp hh).symm⟩
    have hz' := (Finset.mem_filter.mp (ht hi)).2
    exact sub_eq_zero.mpr (hz'.trans (sub_eq_zero.mp hh)))
  let t := min d e
  have hpos : 0 < t := lt_min hd he
  apply hv.2 z t hz hpos
  refine ⟨⟨fun j => Hd j (Finset.mem_univ _) t hpos.le (min_le_left _ _), ?_⟩, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hv.1.1.2, hz.1.2]
    ring
  · intro i
    rw [rowPay_extension]
    have := He i (Finset.mem_univ _) t hpos.le (min_le_right _ _)
    linarith

def dual (A : R → C → ℝ) (j : C) (i : R) : ℝ := - A i j

omit [Fintype C] in
theorem rowPay_dual (A : R → C → ℝ) (p : R → ℝ) (j : C) :
    rowPay (dual A) p j = - colPay A p j := by
  simp [rowPay, colPay, dual, mul_comm]

omit [Fintype C] in
theorem colOptimalAt_dual (A : R → C → ℝ) (v : ℝ) (p : R → ℝ) :
    ColOptimalAt (dual A) (-v) p ↔ RowOptimalAt A v p := by
  simp [ColOptimalAt, RowOptimalAt, rowPay_dual]

theorem tightRows_dual (A : R → C → ℝ) (v : ℝ) (p : R → ℝ) :
    tightRows (dual A) (-v) p = tightCols A v p := by
  classical
  ext j
  simp [tightRows, tightCols, rowPay_dual]

/-- Equal counts at one pair of vertices force equality of the *full*
optimal probability vectors on both sides. No nonsingularity premise. -/
theorem unique_of_simple_vertices {A : R → C → ℝ} {v : ℝ} {p : R → ℝ} {q : C → ℝ}
    (hp : IsVertex (RowOptimalAt A v) p) (hq : IsVertex (ColOptimalAt A v) q)
    (hr : (tightRows A v q).card = (support q).card)
    (hc : (tightCols A v p).card = (support p).card) :
    BothUniqueAt A v ∧ support p = tightRows A v q ∧ support q = tightCols A v p := by
  classical
  obtain ⟨h₁, h₂⟩ := complementary_slackness hp.1 hq.1
  have l₁ := Finset.card_le_card h₁
  have l₂ := Finset.card_le_card h₂
  have e₁ : support p = tightRows A v q := Finset.eq_of_subset_of_card_le h₁ (by omega)
  have e₂ : support q = tightCols A v p := Finset.eq_of_subset_of_card_le h₂ (by omega)
  refine ⟨⟨⟨p, hp.1, ?_⟩, ⟨q, hq.1, ?_⟩⟩, e₁, e₂⟩
  · intro z hz
    obtain ⟨s, u⟩ := complementary_slackness hz hq.1
    have hd : IsVertex (ColOptimalAt (dual A) (-v)) p := by
      simpa only [IsVertex, colOptimalAt_dual] using hp
    apply col_vertex_determined hd ((colOptimalAt_dual A v z).mpr hz)
    · simpa only [e₁] using s
    · simpa only [tightRows_dual, ← e₂] using u
  · intro z hz
    obtain ⟨u, s⟩ := complementary_slackness hp.1 hz
    apply col_vertex_determined hq hz
    · simpa only [e₂] using s
    · simpa only [← e₁] using u

theorem vertex_of_extreme {ι : Type*} {P : (ι → ℝ) → Prop} {x : ι → ℝ}
    (hx : x ∈ (setOf P).extremePoints ℝ) : IsVertex P x := by
  refine ⟨hx.1, ?_⟩
  intro y t hy ht hz
  apply (mem_extremePoints_iff_left.mp hx).2 y hy _ hz
  have h : 0 < 1 + t := by linarith
  refine ⟨t / (1 + t), 1 / (1 + t), div_pos ht h, div_pos zero_lt_one h, ?_, ?_⟩
  · field_simp [ne_of_gt h]
    ring
  · funext i
    change t / (1 + t) * y i + 1 / (1 + t) * (x i + t * (x i - y i)) = x i
    field_simp [ne_of_gt h]
    ring

omit [Fintype R] in
theorem exists_col_vertex {A : R → C → ℝ} {v : ℝ} (hne : ∃ q, ColOptimalAt A v q) :
    ∃ q, IsVertex (ColOptimalAt A v) q := by
  have K : IsCompact {q | ColOptimalAt A v q} := by
    have H : IsClosed (⋂ i : R, {q : C → ℝ | rowPay A q i ≤ v}) :=
      isClosed_iInter fun i => isClosed_le (continuous_finset_sum _ fun j _ =>
        continuous_const.mul (continuous_apply j)) continuous_const
    convert (isCompact_stdSimplex C).inter_right H using 1
    ext q
    simp [ColOptimalAt, IsStrategy, stdSimplex]
  obtain ⟨q, hq⟩ := K.extremePoints_nonempty hne
  exact ⟨q, vertex_of_extreme hq⟩

omit [Fintype C] in
theorem exists_row_vertex {A : R → C → ℝ} {v : ℝ} (hne : ∃ p, RowOptimalAt A v p) :
    ∃ p, IsVertex (RowOptimalAt A v) p := by
  have hn : ∃ p, ColOptimalAt (dual A) (-v) p := by simpa only [colOptimalAt_dual] using hne
  simpa only [IsVertex, colOptimalAt_dual] using exists_col_vertex hn

/-- Any failure of simultaneous uniqueness is witnessed by an actual
optimal vertex with more binding opponent actions than positive coordinates. -/
theorem nonunique_has_extra_tight_vertex {A : R → C → ℝ} {v : ℝ}
    (hP : ∃ p, RowOptimalAt A v p) (hQ : ∃ q, ColOptimalAt A v q)
    (hbad : ¬ BothUniqueAt A v) :
    (∃ p, IsVertex (RowOptimalAt A v) p ∧ (support p).card < (tightCols A v p).card) ∨
    (∃ q, IsVertex (ColOptimalAt A v) q ∧ (support q).card < (tightRows A v q).card) := by
  obtain ⟨p, hp⟩ := exists_row_vertex hP
  obtain ⟨q, hq⟩ := exists_col_vertex hQ
  by_cases hc : (support p).card < (tightCols A v p).card
  · exact Or.inl ⟨p, hp, hc⟩
  by_cases hr : (support q).card < (tightRows A v q).card
  · exact Or.inr ⟨q, hq, hr⟩
  obtain ⟨h₁, h₂⟩ := complementary_slackness hp.1 hq.1
  have l₁ := Finset.card_le_card h₁
  have l₂ := Finset.card_le_card h₂
  exact (hbad (unique_of_simple_vertices hp hq (by omega) (by omega)).1).elim

/-- If a column submatrix has more rows than columns, no nonzero vector
supported on those columns can produce a constant vector on those rows.
This is the injectivity property of the column block augmented by ones. -/
def AffineGeneralPosition (A : R → C → ℝ) : Prop :=
  ∀ (I : Finset R) (J : Finset C), J.card < I.card →
    ∀ (x : C → ℝ) (u : ℝ), (∀ j, j ∉ J → x j = 0) →
      (∀ i ∈ I, rowPay A x i = u) → ∀ j, x j = 0

theorem no_extra_ties_of_general_position {A : R → C → ℝ} (hg : AffineGeneralPosition A)
    {q : C → ℝ} (hq : IsStrategy q) (v : ℝ) : (tightRows A v q).card ≤ (support q).card := by
  classical
  by_contra! hbad
  have hzero := hg (tightRows A v q) (support q) hbad q v (fun j hj => by
    apply le_antisymm _ (hq.1 j)
    by_contra! hpos
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hmass := hq.2
  simp [hzero] at hmass

theorem unique_of_affine_general_position {A : R → C → ℝ} {v : ℝ}
    (hA : AffineGeneralPosition A) (hD : AffineGeneralPosition (dual A))
    (hP : ∃ p, RowOptimalAt A v p) (hQ : ∃ q, ColOptimalAt A v q) : BothUniqueAt A v := by
  obtain ⟨p, hp⟩ := exists_row_vertex hP
  obtain ⟨q, hq⟩ := exists_col_vertex hQ
  have rc := no_extra_ties_of_general_position hA hq.1.1 v
  have cc := no_extra_ties_of_general_position hD hp.1.1 (-v)
  rw [tightRows_dual] at cc
  obtain ⟨h₁, h₂⟩ := complementary_slackness hp.1 hq.1
  have l₁ := Finset.card_le_card h₁
  have l₂ := Finset.card_le_card h₂
  exact (unique_of_simple_vertices hp hq (by omega) (by omega)).1

private theorem activeStep {A : R → C → ℝ} {q d : C → ℝ} {v c : ℝ}
    (hq : ColOptimalAt A v q) (hm : ∑ j, d j = 0)
    (hs : ∀ j, q j = 0 → d j = 0) (ht : ∀ i ∈ tightRows A v q, rowPay A d i = c) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 ≤ t → t ≤ a →
      ColOptimalAt A (v+t*c) (fun j => q j + t*d j) := by
  classical
  obtain ⟨a, ha, Ha⟩ := commonStep Finset.univ (fun j t => 0 ≤ q j + t*d j)
    (fun j _ => affineStep _ _ (hq.1.1 j) (hs j))
  obtain ⟨b, hb, Hb⟩ := commonStep Finset.univ
    (fun i t => 0 ≤ v - rowPay A q i + t*(c-rowPay A d i)) (by
      intro i _
      apply affineStep _ _ (sub_nonneg.mpr (hq.2 i))
      intro he
      have mem : i ∈ tightRows A v q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sub_eq_zero.mp he).symm⟩
      exact sub_eq_zero.mpr (ht i mem).symm)
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro t ht hle
  refine ⟨⟨fun j => Ha j (Finset.mem_univ _) _ ht (hle.trans (min_le_left _ _)), ?_⟩, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm, hq.1.2]
    ring
  · intro i
    have hh := Hb i (Finset.mem_univ _) _ ht (hle.trans (min_le_right _ _))
    have hid : rowPay A (fun j => q j + t*d j) i = rowPay A q i + t*rowPay A d i := by
      unfold rowPay
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hid]
    linarith

/-- The homogeneous kernel of all binding equations, including the common
payoff as an unknown and the mass row, vanishes at an actual optimal vertex. -/
theorem active_vertex_kernel {A : R → C → ℝ} {p : R → ℝ} {q d : C → ℝ} {v c : ℝ}
    (hp : RowOptimalAt A v p) (hq : IsVertex (ColOptimalAt A v) q)
    (hm : ∑ j, d j = 0) (hs : ∀ j, q j = 0 → d j = 0)
    (ht : ∀ i ∈ tightRows A v q, rowPay A d i = c) : c = 0 ∧ ∀ j, d j = 0 := by
  classical
  obtain ⟨a, ha, Ha⟩ := activeStep hq.1 hm hs ht
  have hm' : ∑ j, -d j = 0 := by simp [hm]
  have hs' : ∀ j, q j = 0 → -d j = 0 := fun j h => by simp [hs j h]
  have ht' : ∀ i ∈ tightRows A v q, rowPay A (fun j => -d j) i = -c := by
    intro i hi
    simpa [rowPay, Finset.sum_neg_distrib] using congrArg Neg.neg (ht i hi)
  obtain ⟨b, hb, Hb⟩ := activeStep hq.1 hm' hs' ht'
  let t := min a b
  have hpos : 0 < t := lt_min ha hb
  have hplus := Ha t hpos.le (min_le_left _ _)
  have hminus := Hb t hpos.le (min_le_right _ _)
  have hu := weak_duality hp hplus
  have hl := weak_duality hp hminus
  have hmul : t*c = 0 := by linarith
  have hc := (mul_eq_zero.mp hmul).resolve_left hpos.ne'
  refine ⟨hc, ?_⟩
  subst c
  simp only [neg_zero, mul_zero, add_zero] at hplus hminus
  have hother : ColOptimalAt A v (fun j => q j + 1 * (q j - (q j + t*d j))) := by
    convert hminus using 2
    ring
  have eqn := hq.2 _ 1 hplus zero_lt_one hother
  intro j
  have ej := congrFun eqn j
  change q j + t*d j = q j at ej
  exact (mul_eq_zero.mp (show t*d j = 0 by linarith)).resolve_left hpos.ne'

end GameUniqueness
