import MatrixGames.AtomicScreenRecovery
import MatrixGames.OptimalFaceRestriction
import MatrixGames.MeasurableSaddleSelectors

open MeasureTheory Set Finset Classical
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge
open OptimalFaceSigns

private theorem pad_column {R C : Type*} [Fintype R] [Fintype C] {L : ℕ}
    {B : R → C → ℝ} {F : Fin L → R → ℝ} {q : C → ℝ} {v : ℝ}
    (hq : ColOptimalAt B v q) : ColOptimalAt (OptimalFaceSigns.extend B F) v (SupportLaw.pad q) := by
  refine ⟨SupportLaw.isStrategy_pad hq.1,fun i => ?_⟩
  simpa [OptimalFaceSigns.extend,SupportLaw.pad,rowPay,Fintype.sum_sum_type] using hq.2 i

/-- The actual small-face extension event may be bounded in outer measure.
A Borel envelope uses the equality of the full and restricted values, with
a cutoff on its conditional probability. -/
theorem positive_extension_outer {Ω R C : Type*} [MeasurableSpace Ω]
    [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → R → C → ℝ)
    (hB : Measurable B) (L d : ℕ) (ν : Fin L → Measure (R → ℝ))
    [∀ j, IsProbabilityMeasure (ν j)] (sym : ∀ j, MeasurePreserving (fun x : R → ℝ => -x) (ν j) (ν j))
    (W : Set (Ω × (Fin L → R → ℝ))) (hW : MeasurableSet W)
    (keep : ∀ t s, flip s ⁻¹' (Prod.mk t ⁻¹' W) = Prod.mk t ⁻¹' W) :
    (2:ℝ≥0∞)^L*(P.prod (Measure.pi ν)) ({z | z.2 ∈ smallExtension (B z.1) d} ∩ W) ≤
      capacity L (d+1)*(P.prod (Measure.pi ν)) W := by
  let Y := Fin L → R → ℝ
  let M := Measure.pi ν
  let joint (z : Ω × Y) := OptimalFaceSigns.extend (B z.1) z.2
  have hJoint : Measurable joint := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    cases k with
    | inl j =>
      exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hB.comp measurable_fst))
    | inr j => exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
  let Q : Set (Ω × Y) := {z | Selector.v (joint z) = Selector.v (B z.1)} ∩ W
  have hQ : MeasurableSet Q :=
    (measurableSet_eq_fun (Selector.measurable_v.comp hJoint) (Selector.measurable_v.comp
      (hB.comp measurable_fst))).inter hW
  let A := (2:ℝ≥0∞)^L
  let cap := (capacity L (d+1):ℝ≥0∞)
  let Z := Q ∩ {z | A*M (Prod.mk z.1 ⁻¹' Q) ≤ cap*M (Prod.mk z.1 ⁻¹' W)}
  have hZ : MeasurableSet Z := hQ.inter (measurableSet_le
    (measurable_const.mul ((measurable_measure_prodMk_left hQ).comp measurable_fst))
    (measurable_const.mul ((measurable_measure_prodMk_left hW).comp measurable_fst)))
  have subset : {z : Ω × Y | z.2 ∈ smallExtension (B z.1) d} ∩ W ⊆ Z := by
    rintro ⟨t,F⟩ ⟨⟨v,p,q,hv,hp,hq,hout,hgap⟩,hw⟩
    obtain ⟨hp',hq',_⟩ := capture hp hq.1 hout
    obtain ⟨hvert,et,es⟩ := capture_vertex hp hq hout
    have vf := saddle_value_unique hp hq.1 (Selector.optimal (OptimalFaceSigns.extend (B t) F)).1
      (Selector.optimal (OptimalFaceSigns.extend (B t) F)).2
    have vr := saddle_value_unique hp' hq' (Selector.optimal (B t)).1 (Selector.optimal (B t)).2
    refine ⟨⟨vf.symm.trans vr,hw⟩,?_⟩
    have HH := filtered_extension_probability hp' hvert hv L ν sym (Prod.mk t ⁻¹' W)
      (measurable_prodMk_left hW) (keep t)
    rw [et,es] at HH
    apply (mul_le_mul_left' (measure_mono (t :=
      {F : Y | ∃ u x y, RowOptimalAt (OptimalFaceSigns.extend (B t) F) u x ∧ ColOptimalAt (OptimalFaceSigns.extend (B t) F) u y ∧
        ∀ j, y (.inr j) = 0} ∩ (Prod.mk t ⁻¹' W)) ?_) A).trans
    · exact HH.trans (mul_le_mul_right' (Nat.cast_le.mpr (capacity_mono L (Nat.succ_le_succ hgap))) _)
    · intro F' hz
      have eqn : Selector.v (OptimalFaceSigns.extend (B t) F') = Selector.v (B t) := hz.1
      have row := (Selector.optimal (OptimalFaceSigns.extend (B t) F')).1
      rw [eqn] at row
      exact ⟨⟨_,_,_,row,pad_column (Selector.optimal (B t)).2,fun _ => rfl⟩,hz.2⟩
  apply (mul_le_mul_left' (measure_mono subset) A).trans
  change A*(P.prod M) Z ≤ cap*(P.prod M) W
  rw [Measure.prod_apply hZ,Measure.prod_apply hW,
    ←lintegral_const_mul _ (measurable_measure_prodMk_left hZ),
    ←lintegral_const_mul _ (measurable_measure_prodMk_left hW)]
  apply lintegral_mono
  intro t
  by_cases h : A*M (Prod.mk t ⁻¹' Q) ≤ cap*M (Prod.mk t ⁻¹' W)
  · exact (mul_le_mul_left' (measure_mono (fun _ h' => h'.1)) A).trans h
  · have eqn : Prod.mk t ⁻¹' Z = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun ⟨_,hx⟩ => h hx.2)
    simp [eqn]

private theorem optimum_pull {R C D : Type*} [Fintype R] [Fintype C] [Fintype D]
    (A : R → C → ℝ) (v : ℝ) (q : C → ℝ) (e : D ≃ C) :
    ColOptimalAt A v q ↔ ColOptimalAt (fun i j => A i (e j)) v (q ∘ e) := by
  have mass : (∑ j, q (e j)) = ∑ j, q j := e.sum_comp q
  have pay (i : R) : rowPay (fun i j => A i (e j)) (q ∘ e) i = rowPay A q i :=
    e.sum_comp (fun k => A i k*q k)
  constructor
  · rintro ⟨⟨hn,hs⟩,hp⟩
    exact ⟨⟨fun j => hn _,mass.trans hs⟩,fun i => (pay i).le.trans (hp i)⟩
  · rintro ⟨⟨hn,hs⟩,hp⟩
    exact ⟨⟨fun j => by simpa using hn (e.symm j),mass.symm.trans hs⟩,fun i => (pay i).symm.le.trans (hp i)⟩

theorem vertex_pull {R C D : Type*} [Fintype R] [Fintype C] [Fintype D]
    {A : R → C → ℝ} {v : ℝ} {q : C → ℝ} (e : D ≃ C) (hq : IsVertex (ColOptimalAt A v) q) :
    IsVertex (ColOptimalAt (fun i j => A i (e j)) v) (q ∘ e) := by
  refine ⟨(optimum_pull _ _ _ e).mp hq.1,?_⟩
  intro y t hy ht hy'
  have s (y : D → ℝ) (h : ColOptimalAt (fun i j => A i (e j)) v y) :
      ColOptimalAt A v (y ∘ e.symm) := by
    apply (optimum_pull _ _ _ e).mpr
    simpa [Function.comp_assoc] using h
  have yy := hq.2 (y ∘ e.symm) t (s y hy) ht
    (by simpa [Function.comp_def] using s _ hy')
  funext j
  simpa using congrFun yy (e j)

theorem counts_pull {R C D : Type*} [Fintype R] [Fintype C] [Fintype D]
    (A : R → C → ℝ) (v : ℝ) (q : C → ℝ) (e : D ≃ C) :
    tightRows (fun i j => A i (e j)) v (q ∘ e) = tightRows A v q ∧
    (support (q ∘ e)).card = (support q).card := by
  constructor
  · ext i
    simp only [tightRows,mem_filter,Finset.mem_univ,true_and]
    rw [show rowPay (fun i j => A i (e j)) (q ∘ e) i = rowPay A q i from
      e.sum_comp (fun k => A i k*q k)]
  · have H : support (q ∘ e) = (support q).map e.symm.toEmbedding := by
      ext i
      simp [support,Finset.mem_map_equiv]
    rw [H,card_map]

end GameUniqueness.AtomicBridge
