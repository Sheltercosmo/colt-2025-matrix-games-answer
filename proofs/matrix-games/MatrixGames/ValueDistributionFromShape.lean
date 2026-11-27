import MatrixGames.MixedLawUniquenessAndScores
import MatrixGames.FreshActionThresholds

/-! The CDF of the value follows from shape in probability of the two actual
optimal simplex vectors. The shape input concerns coordinate couplings
only and involves neither game values nor fresh-action probabilities. -/
namespace GameUniqueness.ValueFromShape
open MeasureTheory Filter ProbabilityTheory Real Set ActualSupport ActualDeletion
open scoped NNReal ENNReal Topology BigOperators

/-- After rescaling a Euclidean unit direction by its sum, its simplex
weights agree exactly with the strategy. The coupling compares the indexed
coordinates of that direction with the positive part of a standard Gaussian. -/
def Close {N : ℕ} (w : Fin N → ℝ) (η : ℝ) : Prop :=
  ∃ (u : Fin N → ℝ) (P : ProbabilityMeasure (Fin N × ℝ)),
    (∑ j, (u j)^2) = 1 ∧ 0 < ∑ j, u j ∧
    w = (fun j => u j/(∑ i, u i)) ∧
    (∀ j : Fin N, ((P : Measure (Fin N × ℝ)).map Prod.fst).real {j} = (N:ℝ)⁻¹) ∧
    (P : Measure (Fin N × ℝ)).map Prod.snd = gaussianReal 0 1 ∧
    (∫ t : Fin N × ℝ, |sqrt N*u t.1 - sqrt 2*max t.2 0| ∂(P : Measure (Fin N × ℝ))) ≤ η

theorem Close.mono {N : ℕ} {w : Fin N → ℝ} {η θ : ℝ} (h : Close w η) (le : η ≤ θ) :
    Close w θ := by
  obtain ⟨u,P,unit,mass,eqn,idx,gauss,cost⟩ := h
  exact ⟨u,P,unit,mass,eqn,idx,gauss,cost.trans le⟩

noncomputable def centeredPass (μ : Measure ℝ) {N : ℕ} (w : Fin N → ℝ) (y : ℝ) :=
  sqrt N*((WeightedChar.projectionLaw μ w).real (Iic (y/N))-1/2)

theorem uniform_pass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0 < ∫ x : ℝ, x^2 ∂μ)
    (y ε : ℝ) (hε : 0<ε) :
    ∃ η>0, ∃ M : ℕ, ∀ N≥M, ∀ w : Fin N → ℝ, Close w η →
      |centeredPass μ w y - (y/sqrt π)*gaussianPDFReal 0 ⟨_,hV.le⟩ 0| < ε := by
  classical
  by_contra! H
  have bad (n : ℕ) := H (1/((n:ℝ)+1)) (by positivity) (n+1)
  choose N hN w hw he using bad
  unfold Close at hw
  choose u P unit mass eqn idx gauss cost using hw
  have grow : Tendsto N atTop atTop := tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hN n)) tendsto_id
  have cz := squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) cost
    tendsto_one_div_add_atTop_nhds_zero_nat
  have lim := StrategyThreshold.pass μ sym h₂ hV N grow (fun n => (Nat.succ_pos n).trans_le (hN n))
    u unit mass (fun n => (P n : Measure _)) idx gauss cz y
  obtain ⟨n,good⟩ := (Metric.tendsto_nhds.mp lim ε hε).exists
  rw [Real.dist_eq] at good
  have fail := he n
  rw [eqn n] at fail
  exact (not_lt_of_ge fail) good

/-- Weak upper and lower thresholds are interchanged by sign reflection,
including any atom at the threshold. -/
theorem upper_eq_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {N : ℕ} (w : Fin N → ℝ) (a : ℝ) :
    (Measure.pi fun _ : Fin N => μ).real {s | a≤∑ i, w i*s i} =
      (WeightedChar.projectionLaw μ w).real (Iic (-a)) := by
  let ξ := Measure.pi fun _ : Fin N => μ
  let neg := fun s : Fin N → ℝ => -s
  have pres : MeasurePreserving neg ξ ξ :=
    measurePreserving_pi (f := fun _ (x:ℝ) => -x) _ _ (fun _ => sym)
  let f := fun s : Fin N → ℝ => ∑ i, w i*s i
  have fm : Measurable f := by dsimp [f]; fun_prop
  have hm : MeasurableSet (f ⁻¹' Iic (-a)) := fm measurableSet_Iic
  change (ξ {s | a≤f s}).toReal = ((ξ.map f) (Iic (-a))).toReal
  rw [Measure.map_apply fm measurableSet_Iic,←pres.measure_preimage hm.nullMeasurableSet]
  congr 2
  ext s
  change a≤∑ i, w i*s i ↔ (∑ i, w i*(-s i))≤-a
  simp [Finset.sum_neg_distrib]

theorem threshold_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {N : ℕ} (z : Flat N N) (y : ℝ) :
    ScoreInversion.threshold μ z y =
      centeredPass μ (Selector.q (readBoard z)) y -
        centeredPass μ (Selector.p (readBoard z)) (-y) := by
  let A := readBoard z
  have qcdf : (Measure.pi fun _ : Fin N => μ).real {s | (∑ j, s j*Selector.q A j) ≤ y/N} =
      (WeightedChar.projectionLaw μ (Selector.q A)).real (Iic (y/N)) := by
    unfold WeightedChar.projectionLaw Measure.real
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 2
    ext s
    simp [mul_comm]
  dsimp only [ScoreInversion.threshold,centeredPass]
  change sqrt N*(_-_) = sqrt N*(_-1/2)-sqrt N*(_-1/2)
  rw [qcdf,upper_eq_lower μ sym (Selector.p A) (y/N),neg_div]
  ring

/-- Only an outer probability of failure is needed, so no measurable
choice of the finite-index coupling is required. -/
def ShapeInProbability (μ : Measure ℝ) : Prop :=
  ∀ η>0, Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real
    {z | ¬(Close (Selector.q (readBoard z)) η ∧ Close (Selector.p (readBoard z)) η)})
    atTop (𝓝 0)

theorem threshold_of_shape (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0 < ∫ x : ℝ, x^2 ∂μ)
    (shape : ShapeInProbability μ) (y δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z |
      δ ≤ |ScoreInversion.threshold μ z y - 2*(y/sqrt π)*gaussianPDFReal 0 ⟨_,hV.le⟩ 0|})
      atTop (𝓝 0) := by
  obtain ⟨η,hη,M,bq⟩ := uniform_pass μ sym h₂ hV y (δ/2) (half_pos hδ)
  obtain ⟨θ,hθ,K,bp⟩ := uniform_pass μ sym h₂ hV (-y) (δ/2) (half_pos hδ)
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (shape (min η θ) (lt_min hη hθ))
  filter_upwards [eventually_ge_atTop (max M K)] with n hn
  haveI : IsProbabilityMeasure (law μ (n+1) (n+1)) := ⟨by simp [law,Measure.pi_univ]⟩
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  rintro z hz ⟨hq,hp⟩
  have qbd := bq (n+1) (by omega) _ (hq.mono (min_le_left _ _))
  have pbd := bp (n+1) (by omega) _ (hp.mono (min_le_right _ _))
  change δ ≤ |ScoreInversion.threshold μ z y - _| at hz
  rw [threshold_eq μ sym] at hz
  rw [neg_div,neg_mul] at pbd
  obtain ⟨q₁,q₂⟩ := abs_lt.mp qbd
  obtain ⟨p₁,p₂⟩ := abs_lt.mp pbd
  apply (not_lt_of_ge hz)
  rw [abs_lt]
  constructor <;> linarith

/-- Pointwise value CDF for every symmetric mixed law of positive finite
variance, conditional only on the actual optimal strategies' shape. -/
theorem value_cdf_of_shape (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0 < ∫ x : ℝ, x^2 ∂μ)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (shape : ShapeInProbability μ) (y : ℝ) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z | ScoreInversion.scaledValue z ≤ y})
      atTop (𝓝 ((gaussianReal 0 (1/2)).real (Iic (2*(y/sqrt π)*gaussianPDFReal 0 ⟨_,hV.le⟩ 0)))) :=
  MixedGeneral.value_cdf_of_threshold μ sym hd y _ (threshold_of_shape μ sym h₂ hV shape y)

/-- The CDF in the original payoff units has variance π² times the cell
variance divided by four. -/
theorem gaussian_rescale (s y : ℝ) (hs : 0<s) :
    (gaussianReal 0 (1/2)).real (Iic (2*(y/sqrt π)*gaussianPDFReal 0 ⟨s,hs.le⟩ 0)) =
      (gaussianReal 0 ⟨π^2*s/4,by positivity⟩).real (Iic y) := by
  let c := sqrt π*sqrt (2*π*s)/2
  have hc : 0<c := by dsimp [c]; positivity
  have m := gaussianReal_map_const_mul (μ := 0) (v := (1/2:ℝ≥0)) c
  have m' : (gaussianReal 0 (1/2)).map (c * ·) = gaussianReal 0 ⟨π^2*s/4,by positivity⟩ := by
    rw [m,mul_zero]
    congr 1
    apply NNReal.coe_injective
    change c^2*(1/2:ℝ) = π^2*s/4
    dsimp [c]
    rw [div_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt (by positivity)]
    ring
  rw [←m']
  simp only [Measure.real,Measure.map_apply (measurable_const_mul c) measurableSet_Iic]
  congr 2
  ext x
  change x ≤ 2*(y/sqrt π)*gaussianPDFReal 0 ⟨s,hs.le⟩ 0 ↔ c*x≤y
  rw [show 2*(y/sqrt π)*gaussianPDFReal 0 ⟨s,hs.le⟩ 0 = y/c by
    simp [gaussianPDFReal,c,div_eq_mul_inv]; ring,mul_comm,←le_div_iff₀ hc]

theorem value_gaussian_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0 < ∫ x : ℝ, x^2 ∂μ)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (shape : ShapeInProbability μ) (y : ℝ) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z | ScoreInversion.scaledValue z ≤ y})
      atTop (𝓝 ((gaussianReal 0 ⟨π^2*(∫ x : ℝ, x^2 ∂μ)/4,by positivity⟩).real (Iic y))) := by
  rw [←gaussian_rescale _ y hV]
  exact value_cdf_of_shape μ sym h₂ hV hd shape y

end GameUniqueness.ValueFromShape
