import MatrixGames.SaddleSelectorStability
import MatrixGames.AtomicProjectionBound

/-! A common Gaussian perturbation of actual iid cells. Fresh-constraint
passing probabilities can jump only by the mass at the limiting tie. -/
namespace GameUniqueness.PoissonBridge
open Set Filter MeasureTheory ProbabilityTheory Selector ActualSupport ActualDeletion
open scoped BigOperators Topology symmDiff ENNReal

/-- For finite measures, eventual pointwise exclusion off an arbitrary
exceptional set bounds the limiting measures of the bad events. -/
theorem eventual_probability_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (E : ℕ → Set Ω) (hm : ∀ k, MeasurableSet (E k)) (D : Set Ω)
    (h : ∀ x ∉ D, ∀ᶠ k in atTop, x ∉ E k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, P.real (E k) ≤ P.real D+ε := by
  let U := fun k : ℕ => ⋃ j ≥ k, E j
  have inc : (⋂ k, U k) ⊆ D := by
    intro x hx
    by_contra hn
    obtain ⟨k,hk⟩ := eventually_atTop.mp (h x hn)
    obtain ⟨j,hj,hxj⟩ := mem_iUnion.mp (mem_iInter.mp hx k) |>.imp fun j hj => mem_iUnion.mp hj
    exact hk j hj hxj
  have hmU (k) : MeasurableSet (U k) := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm j
  have anti : Antitone U := by
    intro i j h x hx
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    obtain ⟨hj,hl⟩ := mem_iUnion.mp hl
    exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨h.trans hj,hl⟩⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iInter_atTop (μ := P) (fun k => (hmU k).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩)
  have upper : P.real (⋂ k, U k) < P.real D+ε := (measureReal_mono inc).trans_lt (lt_add_of_pos_right _ he)
  filter_upwards [lim.eventually (gt_mem_nhds upper)] with k hk
  exact (measureReal_mono (show E k ⊆ U k from fun x hx => mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨le_rfl,hx⟩⟩)).trans hk.le

private theorem le_probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X Y : ℕ → Ω → ℝ) (x y : Ω → ℝ) (hm : ∀ k, MeasurableSet {w | X k w ≤ Y k w})
    (h0 : MeasurableSet {w | x w ≤ y w})
    (hx : ∀ w, Tendsto (fun k => X k w) atTop (𝓝 (x w)))
    (hy : ∀ w, Tendsto (fun k => Y k w) atTop (𝓝 (y w))) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ k in atTop, |P.real {w | X k w ≤ Y k w} - P.real {w | x w ≤ y w}| ≤ P.real {w | x w = y w}+ε := by
  let E := fun k => {w | X k w ≤ Y k w} ∆ {w | x w ≤ y w}
  have bd := eventual_probability_le P E (fun k => (hm k).symmDiff h0) {w | x w = y w} (ε := ε) ?_ he
  · filter_upwards [bd] with k hk
    exact (abs_measureReal_sub_le_measureReal_symmDiff (hm k).nullMeasurableSet h0.nullMeasurableSet).trans hk
  · intro w hw
    change x w ≠ y w at hw
    rcases lt_or_gt_of_ne hw with h|h
    · filter_upwards [(hx w).eventually_lt (hy w) h] with k hk
      simp [E,mem_symmDiff,h.le,hk.le]
    · filter_upwards [(hy w).eventually_lt (hx w) h] with k hk
      simp [E,mem_symmDiff,not_le_of_gt h,not_le_of_gt hk]

noncomputable def smoothStep (k : ℕ) : ℝ := ((k+1:ℕ):ℝ)⁻¹
noncomputable def smoothLaw (μ : Measure ℝ) (k : ℕ) := SmoothedTightWitness.smoothed μ (smoothStep k)
instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) : IsProbabilityMeasure (smoothLaw μ k) :=
  inferInstanceAs (IsProbabilityMeasure (SmoothedTightWitness.smoothed μ _))
instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) : NoAtoms (smoothLaw μ k) :=
  SmoothedTightWitness.smoothed_noAtoms μ (by unfold smoothStep; positivity)

variable {I : Type*} [Fintype I]
noncomputable def cellCoupling (μ : Measure ℝ) (I : Type*) [Fintype I] :=
  Measure.pi fun _ : I => μ.prod (gaussianReal 0 1)
instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (cellCoupling μ I) := by
  classical
  unfold cellCoupling
  exact ⟨by simp [Measure.pi_univ]⟩

def baseDraw (w : I → ℝ×ℝ) : I → ℝ := fun i => (w i).1
noncomputable def smoothDraw (k : ℕ) (w : I → ℝ×ℝ) : I → ℝ := fun i => (w i).1+smoothStep k*(w i).2

theorem baseDraw_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving baseDraw (cellCoupling μ I) (Measure.pi fun _ : I => μ) :=
  measurePreserving_pi _ _ fun _ => ⟨measurable_fst,by simp⟩
theorem smoothDraw_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (smoothDraw k) (cellCoupling μ I) (Measure.pi fun _ : I => smoothLaw μ k) :=
  measurePreserving_pi _ _ fun _ => ⟨measurable_fst.add (measurable_const.mul measurable_snd),rfl⟩
omit [Fintype I] in
theorem smoothDraw_limit (w : I → ℝ×ℝ) : Tendsto (fun k => smoothDraw k w) atTop (𝓝 (baseDraw w)) := by
  have l : Tendsto smoothStep atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [baseDraw,smoothDraw,zero_mul,add_zero] using
    (tendsto_const_nhds (x := (w i).1)).add (l.mul_const (w i).2)

/-- At an original board with unique strategies, along an arbitrary board
perturbation and the actual iid Gaussian cell smoothing, the jumps in the
two passing probabilities are bounded by d raised to the active support. -/
theorem pass_stability (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    {b : Flat (n+1) (n+1)} {B : ℕ → Flat (n+1) (n+1)}
    (hu : BothUniqueAt (readBoard b) (v (readBoard b))) (hB : Tendsto B atTop (𝓝 b))
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ k in atTop,
      |((mark (smoothLaw μ k) (readBoard (B k))).1:ℝ)-((mark μ (readBoard b)).1:ℝ)| ≤
        (AtomicBridge.atomMass μ).toReal^(support (q (readBoard b))).card+ε ∧
      |((mark (smoothLaw μ k) (readBoard (B k))).2.1:ℝ)-((mark μ (readBoard b)).2.1:ℝ)| ≤
        (AtomicBridge.atomMass μ).toReal^(support (p (readBoard b))).card+ε := by
  let P := cellCoupling μ (Fin (n+1))
  let A := readBoard b
  let C := fun k => readBoard (B k)
  let row := fun (f : Fin (n+1) → ℝ) (r : Fin (n+1) → ℝ) => ∑ j, r j*f j
  have rm (f : Fin (n+1) → ℝ) : Measurable (row f) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const
  let R := fun k (w : Fin (n+1) → ℝ×ℝ) => row (q (C k)) (smoothDraw k w)
  let T := fun k (w : Fin (n+1) → ℝ×ℝ) => row (p (C k)) (smoothDraw k w)
  let r := fun w => row (q A) (baseDraw w)
  let t := fun w => row (p A) (baseDraw w)
  obtain ⟨hp,hq,hv⟩ := selector_tendsto hu hB
  have limit (f : ℕ → Fin (n+1) → ℝ) (g : Fin (n+1) → ℝ) (hg : Tendsto f atTop (𝓝 g)) (w) :
      Tendsto (fun k => row (f k) (smoothDraw k w)) atTop (𝓝 (row g (baseDraw w))) :=
    tendsto_finset_sum _ fun i _ => ((tendsto_pi_nhds.mp (smoothDraw_limit w)) i).mul ((tendsto_pi_nhds.mp hg) i)
  have rpres (k) := smoothDraw_preserving (I := Fin (n+1)) μ k
  have bpres := baseDraw_preserving (I := Fin (n+1)) μ
  have d (f : Fin (n+1) → ℝ) : P.real {w | row f (baseDraw w) = v A} ≤
      (AtomicBridge.atomMass μ).toReal^(support f).card := by
    change (P (baseDraw ⁻¹' {z | row f z = v A})).toReal ≤ _
    rw [bpres.measure_preimage (measurableSet_eq_fun (rm f) measurable_const).nullMeasurableSet,←ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (ENNReal.pow_ne_top (by exact measure_ne_top _ _))
      (AtomicBridge.strategy_point_le μ f (v A))
  have rr := le_probability P R (fun k _ => v (C k)) r (fun _ => v A)
    (fun k => measurableSet_le ((rm _).comp (rpres k).measurable) measurable_const)
    (measurableSet_le ((rm _).comp bpres.measurable) measurable_const)
    (limit _ _ hq) (fun _ => hv) he
  have tt := le_probability P (fun k _ => v (C k)) T (fun _ => v A) t
    (fun k => measurableSet_le measurable_const ((rm _).comp (rpres k).measurable))
    (measurableSet_le measurable_const ((rm _).comp bpres.measurable))
    (fun _ => hv) (limit _ _ hp) he
  have ff (m : Measure ℝ) [IsProbabilityMeasure m] (f : (Fin (n+1) → ℝ×ℝ) → Fin (n+1) → ℝ)
      (h : MeasurePreserving f P (Measure.pi fun _ : Fin (n+1) => m)) (D : Board (Fin (n+1)) (Fin (n+1))) :
      P.real {w | row (q D) (f w) ≤ v D} = ((mark m D).1:ℝ) ∧
      P.real {w | v D ≤ row (p D) (f w)} = ((mark m D).2.1:ℝ) := by
    constructor
    · change (P (f ⁻¹' {x | row (q D) x ≤ v D})).toReal = _
      rw [h.measure_preimage (measurableSet_le (rm _) measurable_const).nullMeasurableSet]
      rfl
    · change (P (f ⁻¹' {x | v D ≤ row (p D) x})).toReal = _
      rw [h.measure_preimage (measurableSet_le measurable_const (rm _)).nullMeasurableSet]
      simp only [mark,G,row,mul_comm]
      rfl
  filter_upwards [rr,tt] with k hr ht
  change |P.real {w | row (q (C k)) (smoothDraw k w) ≤ v (C k)}-P.real {w | row (q A) (baseDraw w) ≤ v A}| ≤ _ at hr
  change |P.real {w | v (C k) ≤ row (p (C k)) (smoothDraw k w)}-P.real {w | v A ≤ row (p A) (baseDraw w)}| ≤ _ at ht
  rw [(ff _ _ (rpres k) _).1,(ff _ _ bpres _).1] at hr
  rw [(ff _ _ (rpres k) _).2,(ff _ _ bpres _).2] at ht
  refine ⟨hr.trans (add_le_add_right (d _) _),ht.trans (add_le_add_right ?_ _)⟩
  simpa only [eq_comm] using d (p A)

end GameUniqueness.PoissonBridge
