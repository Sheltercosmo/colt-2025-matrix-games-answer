import MatrixGames.MeasurableBasisCandidate
import MatrixGames.FiniteMatrixMinimax
import MatrixGames.MarkedSupportExtensionLaw
import Mathlib.MeasureTheory.Measure.Prod

/-! Global Borel saddle strategies, including at matrices with ties. -/
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace GameUniqueness.Selector

variable {R C : Type*} [Fintype R] [Fintype C]
private abbrev Board (R C : Type*) := R → C → ℝ
private abbrev Saddle (R C : Type*) := (R → ℝ) × (C → ℝ) × ℝ
private abbrev Mask (R C : Type*) := {m : Finset R × Finset C // m.1.card = m.2.card}
private abbrev Label (R C : Type*) := Mask C R × Mask R C

private noncomputable def candidate (m : Mask R C) (A : Board R C) : (C → ℝ) × ℝ := by
  classical
  let c := coreCandidate (coreOrder m.val.1 m.val.2 m.property) (fun x => A x.1 x.2)
  exact (fun j => if hj : j ∈ m.val.2 then c (some ⟨j,hj⟩) else 0, c none)

omit [Fintype R] [Fintype C] in
private theorem meas_candidate (m : Mask R C) : Measurable (candidate m) := by
  classical
  have hcoord : Measurable (fun A : Board R C => fun x : m.val.1 × m.val.2 => A x.1 x.2) := by
    apply measurable_pi_iff.mpr
    intro x
    exact (measurable_pi_apply (x.2:C)).comp (measurable_pi_apply (x.1:R))
  have hm := (coreCandidate_measurable (coreOrder m.val.1 m.val.2 m.property)).comp hcoord
  refine Measurable.prodMk (measurable_pi_iff.mpr fun j => ?_) ((measurable_pi_apply none).comp hm)
  by_cases hj : j ∈ m.val.2
  · simpa only [candidate,dif_pos hj] using (measurable_pi_apply (some ⟨j,hj⟩)).comp hm
  · simp only [candidate,dif_neg hj]
    exact measurable_const

private theorem recover {A : Board R C} {v : ℝ} {p : R → ℝ} {q : C → ℝ}
    (hp : RowOptimalAt A v p) (hq : IsVertex (ColOptimalAt A v) q) :
    ∃ m : Mask R C, candidate m A = (q,v) := by
  classical
  obtain ⟨I,h,_,he⟩ := optimal_vertex_is_candidate hp hq
  refine ⟨⟨(I,support q),h⟩,?_⟩
  simp only [candidate,he,Option.elim_some,Option.elim_none,Prod.mk.injEq,and_true]
  funext j
  split_ifs with hj
  · rfl
  · apply le_antisymm (hq.1.1.1 j)
    exact le_of_not_gt fun gt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩)

private noncomputable def trial (l : Label R C) (A : Board R C) : Saddle R C :=
  ((candidate l.1 (dual A)).1, candidate l.2 A)

omit [Fintype R] [Fintype C] in
private theorem meas_trial (l : Label R C) : Measurable (trial l) := by
  have hd : Measurable (dual (R := R) (C := C)) := by
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun A : Board R C => -(A i j))
    have hij : Measurable (fun A : Board R C => A i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact hij.neg
  exact ((meas_candidate l.1).fst.comp hd).prodMk (meas_candidate l.2)

private def valid (A : Board R C) (z : Saddle R C) : Prop :=
  RowOptimalAt A z.2.2 z.1 ∧ ColOptimalAt A z.2.2 z.2.1

private theorem meas_strategy {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {f : Ω → I → ℝ} (hf : Measurable f) : MeasurableSet {x | IsStrategy (f x)} := by
  simp only [IsStrategy,Set.setOf_and,Set.setOf_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const
    ((measurable_pi_apply i).comp hf)).inter (measurableSet_eq_fun
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp hf) measurable_const)

private theorem meas_valid (l : Label R C) : MeasurableSet {A | valid A (trial l A)} := by
  have hm := meas_trial l
  simp only [valid,RowOptimalAt,ColOptimalAt,setOf_and,setOf_forall]
  refine ((meas_strategy hm.fst).inter (MeasurableSet.iInter fun j =>
    measurableSet_le hm.snd.snd ?_)).inter ((meas_strategy hm.snd.fst).inter
      (MeasurableSet.iInter fun i => measurableSet_le ?_ hm.snd.snd))
  · exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hm.fst).mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  · exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp (measurable_pi_apply i)).mul ((measurable_pi_apply j).comp hm.snd.fst)

private noncomputable def first : List (Label R C) → Board R C → Saddle R C
  | [], _ => 0
  | l::ls, A => @ite _ (valid A (trial l A)) (Classical.propDecidable _) (trial l A) (first ls A)

private theorem first_meas (ls : List (Label R C)) : Measurable (first ls) := by
  induction ls with
  | nil => exact measurable_const
  | cons l _ ih => exact (meas_trial l).ite (meas_valid l) ih

private theorem first_valid (ls : List (Label R C)) (A : Board R C)
    (h : ∃ l ∈ ls, valid A (trial l A)) : valid A (first ls A) := by
  classical
  induction ls with
  | nil => simp at h
  | cons l ls ih =>
    by_cases hl : valid A (trial l A)
    · simpa only [first,if_pos hl] using hl
    · rw [first,if_neg hl]
      apply ih
      obtain ⟨j,hj,hv⟩ := h
      exact ⟨j,(List.mem_cons.mp hj).resolve_left (fun e => hl (e ▸ hv)),hv⟩

private noncomputable def selected (A : Board R C) : Saddle R C := by
  classical
  exact first (Finset.univ : Finset (Label R C)).toList A

private theorem meas_selected : Measurable (selected (R := R) (C := C)) := first_meas _

/-- The two globally selected optimal strategies and their common value. -/
noncomputable def p (A : R → C → ℝ) : R → ℝ := (selected A).1
noncomputable def q (A : R → C → ℝ) : C → ℝ := (selected A).2.1
noncomputable def v (A : R → C → ℝ) : ℝ := (selected A).2.2

theorem measurable_p : Measurable (p (R := R) (C := C)) := meas_selected.fst
theorem measurable_q : Measurable (q (R := R) (C := C)) := meas_selected.snd.fst
theorem measurable_v : Measurable (v (R := R) (C := C)) := meas_selected.snd.snd

theorem optimal [Nonempty R] [Nonempty C] (A : R → C → ℝ) :
    RowOptimalAt A (v A) (p A) ∧ ColOptimalAt A (v A) (q A) := by
  classical
  obtain ⟨w,p₀,q₀,hp₀,hq₀⟩ := exists_saddle A
  obtain ⟨x,hx⟩ := exists_row_vertex ⟨p₀,hp₀⟩
  obtain ⟨y,hy⟩ := exists_col_vertex ⟨q₀,hq₀⟩
  obtain ⟨mc,hc⟩ := recover hx.1 hy
  have hr : RowOptimalAt (dual A) (-w) y := by
    refine ⟨hy.1.1,?_⟩
    intro i
    simpa [colPay,rowPay,dual,mul_comm,Finset.sum_neg_distrib] using neg_le_neg (hy.1.2 i)
  have hxd : IsVertex (ColOptimalAt (dual A) (-w)) x := by
    simpa only [IsVertex,colOptimalAt_dual] using hx
  obtain ⟨mr,hm⟩ := recover hr hxd
  apply first_valid
  refine ⟨(mr,mc),by simp,?_⟩
  simpa only [valid,trial,hm,hc] using And.intro hx.1 hy.1

/-- On a unique board the finite ordering has no effect on the selected pair. -/
theorem eq_of_unique [Nonempty R] [Nonempty C] {A : R → C → ℝ} {w : ℝ}
    {x : R → ℝ} {y : C → ℝ} (hu : BothUniqueAt A w)
    (hx : RowOptimalAt A w x) (hy : ColOptimalAt A w y) :
    v A = w ∧ p A = x ∧ q A = y := by
  obtain ⟨hp,hq⟩ := optimal A
  obtain rfl := saddle_value_unique hp hq hx hy
  exact ⟨rfl,hu.1.unique hp hx,hu.2.unique hq hy⟩

private theorem measurable_support_eq {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (f : Ω → I → ℝ) (hf : Measurable f) (S : Finset I) :
    MeasurableSet {x | support (f x) = S} := by
  classical
  have he : {x | support (f x) = S} =
      (⋂ i ∈ S, {x | 0 < f x i}) ∩ (⋂ i ∉ S, {x | ¬ 0 < f x i}) := by
    ext x
    simp only [mem_setOf_eq,mem_inter_iff,mem_iInter,Finset.ext_iff,support,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · intro h
      exact ⟨fun i hi => (h i).mpr hi, fun i hi hp => hi ((h i).mp hp)⟩
    · rintro ⟨hin,hout⟩ i
      exact ⟨fun hp => Classical.byContradiction fun h => hout i h hp, hin i⟩
  rw [he]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply i).comp hf)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (measurableSet_lt measurable_const ((measurable_pi_apply i).comp hf)).compl)

theorem measurableSet_rowSupport (S : Finset R) :
    MeasurableSet {A : R → C → ℝ | support (p A) = S} := measurable_support_eq _ measurable_p _
theorem measurableSet_colSupport (S : Finset C) :
    MeasurableSet {A : R → C → ℝ | support (q A) = S} := measurable_support_eq _ measurable_q _

private theorem measurable_size {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (f : Ω → I → ℝ) (hf : Measurable f) : Measurable fun x => (support (f x)).card := by
  apply measurable_to_countable'
  intro k
  have he : (fun x => (support (f x)).card) ⁻¹' {k} =
      ⋃ (S : Finset I) (_ : S.card = k), {x | support (f x) = S} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_setOf_eq]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,h'⟩ => h' ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => measurable_support_eq f hf S

/-- Row and column support sizes are kept separate at degenerate matrices. -/
noncomputable def K (A : R → C → ℝ) : ℕ := (support (p A)).card
noncomputable def colK (A : R → C → ℝ) : ℕ := (support (q A)).card
theorem measurable_K : Measurable (K (R := R) (C := C)) := measurable_size _ measurable_p
theorem measurable_colK : Measurable (colK (R := R) (C := C)) := measurable_size _ measurable_q

/-- Passing probabilities for one independent fresh row or column. -/
noncomputable def F (rows : Measure (C → ℝ)) (A : R → C → ℝ) : ℝ≥0 :=
  (rows {a | ∑ j, a j * q A j ≤ v A}).toNNReal
noncomputable def G (cols : Measure (R → ℝ)) (A : R → C → ℝ) : ℝ≥0 :=
  (cols {b | v A ≤ ∑ i, p A i * b i}).toNNReal

theorem measurable_F (rows : Measure (C → ℝ)) [SFinite rows] :
    Measurable (F (R := R) rows) := by
  let E : Set (Board R C × (C → ℝ)) := {z | ∑ j, z.2 j * q z.1 j ≤ v z.1}
  have hE : MeasurableSet E := measurableSet_le
    (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_snd).mul
      ((measurable_pi_apply j).comp (measurable_q.comp measurable_fst)))
    (measurable_v.comp measurable_fst)
  exact (measurable_measure_prodMk_left (ν := rows) hE).ennreal_toNNReal

theorem measurable_G (cols : Measure (R → ℝ)) [SFinite cols] :
    Measurable (G (C := C) cols) := by
  let E : Set (Board R C × (R → ℝ)) := {z | v z.1 ≤ ∑ i, p z.1 i * z.2 i}
  have hE : MeasurableSet E := measurableSet_le (measurable_v.comp measurable_fst)
    (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp
      (measurable_p.comp measurable_fst)).mul ((measurable_pi_apply i).comp measurable_snd))
  exact (measurable_measure_prodMk_left (ν := cols) hE).ennreal_toNNReal

theorem coe_F (rows : Measure (C → ℝ)) [IsFiniteMeasure rows] (A : R → C → ℝ) :
    (F rows A : ℝ≥0∞) = rows {a | ∑ j, a j * q A j ≤ v A} :=
  ENNReal.coe_toNNReal (measure_ne_top _ _)
theorem coe_G (cols : Measure (R → ℝ)) [IsFiniteMeasure cols] (A : R → C → ℝ) :
    (G cols A : ℝ≥0∞) = cols {b | v A ≤ ∑ i, p A i * b i} :=
  ENNReal.coe_toNNReal (measure_ne_top _ _)

theorem F_le_one (rows : Measure (C → ℝ)) [IsProbabilityMeasure rows] (A : R → C → ℝ) :
    F rows A ≤ 1 := by
  apply ENNReal.coe_le_coe.mp
  rw [coe_F,ENNReal.coe_one]
  exact prob_le_one
theorem G_le_one (cols : Measure (R → ℝ)) [IsProbabilityMeasure cols] (A : R → C → ℝ) :
    G cols A ≤ 1 := by
  apply ENNReal.coe_le_coe.mp
  rw [coe_G,ENNReal.coe_one]
  exact prob_le_one

/-- The selected actual core integrates directly into the marked extension law.
The mark can be any measurable event on the original core board. -/
theorem marked_extension [Nonempty R] [Nonempty C] {U V : Type*} [Fintype U] [Fintype V]
    (μ : Measure (R → C → ℝ)) (rows : Measure (C → ℝ)) (cols : Measure (R → ℝ))
    [IsProbabilityMeasure rows] [IsProbabilityMeasure cols]
    (E : Set (R → C → ℝ)) (he : MeasurableSet E)
    (d : (R → C → ℝ) × ((U → C → ℝ) × (V → R → ℝ)) → U → V → ℝ) :
    (μ.prod ((Measure.pi (fun _ : U => rows)).prod (Measure.pi (fun _ : V => cols))))
      {w | w.1 ∈ E ∧
        RowOptimalAt (SupportLaw.board w.1 w.2.1 w.2.2 (d w)) (v w.1) (SupportLaw.pad (p w.1)) ∧
        ColOptimalAt (SupportLaw.board w.1 w.2.1 w.2.2 (d w)) (v w.1) (SupportLaw.pad (q w.1))} =
      ∫⁻ A in E, (F rows A : ℝ≥0∞) ^ Fintype.card U * (G cols A : ℝ≥0∞) ^ Fintype.card V ∂μ := by
  simp only [coe_F,coe_G]
  exact SupportLaw.marked_extension_probability μ rows cols id p q v measurable_p measurable_q
    measurable_v E he (fun A _ => (optimal A).1) (fun A _ => (optimal A).2) d

/-- The Borel saddle selector uses at most as many rows as there are
columns, including at games with ties. Every candidate comes from a square
minor, and choosing the first valid candidate preserves this support bound. -/
theorem row_support_le_columns (A : R → C → ℝ) : (support (p A)).card≤Fintype.card C := by
  classical
  have trial_bound (l : Label R C) : (support (trial l A).1).card ≤ Fintype.card C := by
    have sub : support (trial l A).1 ⊆ l.1.val.2 := by
      intro i hi
      by_contra absent
      have pos := (Finset.mem_filter.mp hi).2
      change 0<(candidate l.1 (dual A)).1 i at pos
      simp [candidate,absent] at pos
    exact (Finset.card_le_card sub).trans (l.1.property.symm.le.trans (Finset.card_le_univ _))
  have bound (ls : List (Label R C)) : (support (first ls A).1).card≤Fintype.card C := by
    induction ls with
    | nil => simp [first,support]
    | cons l _ ih =>
      by_cases h : valid A (trial l A)
      · simpa only [first,if_pos h] using trial_bound l
      · simpa only [first,if_neg h] using ih
  exact bound _


end GameUniqueness.Selector
