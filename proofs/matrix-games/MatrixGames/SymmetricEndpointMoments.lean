import MatrixGames.AtomlessnessOfGameValue

/-! Finite-size endpoint moments with positive-part truncation of each cell.
The final example records the effect of an order growing with board size. -/
namespace GameUniqueness.SymmetricEndpoint
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

private theorem preserving_integral {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {g : E → F} (h : MeasurePreserving g μ ν)
    (f : F → ℝ) (hf : Measurable f) :
    (∫ x, f (g x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

private theorem pos_integrable (μ : Measure ℝ) (h₂ : Integrable (fun x : ℝ => x^2) μ) :
    Integrable (fun x : ℝ => (max x 0)^2) μ := by
  apply h₂.mono' ((measurable_id.max measurable_const).pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_sq]
  rcases le_total x 0 with h|h
  · simp [max_eq_right h,sq_nonneg]
  · simp [max_eq_left h]

/-- Clipping to the positive part improves the one-sided estimate for any
cell law. The clipping is applied to each entry before the product bound. -/
theorem positive_endpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) :
    (∫ b, (max (boardValue hn b) 0)^(2*n) ∂iidColumns μ n) ≤
      (n * (∫ x, (max x 0)^2 ∂μ))^n := by
  let g := fun x : ℝ => max x 0
  let η := μ.map g
  have hm : Measurable g := measurable_id.max measurable_const
  haveI : IsProbabilityMeasure η := isProbabilityMeasure_map hm.aemeasurable
  have hpres : MeasurePreserving g μ η := ⟨hm,rfl⟩
  have hi : Integrable (fun x : ℝ => x^2) η :=
    (hpres.integrable_comp ((measurable_id.pow_const 2).aestronglyMeasurable)).mp (pos_integrable μ h₂)
  let f := fun b => (max (boardValue hn b) 0)^(2*n)
  have hf : Measurable f := ((measurable_boardValue hn).max measurable_const).pow_const _
  have hP := AtomlessValue.iid_map_cells μ η g hpres n
  obtain ⟨hI,hB⟩ := iid_positive_endpoint_moment η hn hi
  obtain ⟨hμ,_⟩ := iid_positive_endpoint_moment μ hn h₂
  have hl (b : BandLaw.Board n) : f b ≤ f (fun j i => g (b j i)) :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (boardValue_mono hn (fun j i => le_max_left _ _))) _
  have h := integral_mono hμ ((hP.integrable_comp hf.aestronglyMeasurable).mpr hI) hl
  change (∫ b, f b ∂iidColumns μ n) ≤ ∫ b, f (fun j i => g (b j i)) ∂iidColumns μ n at h
  rw [preserving_integral hP f hf] at h
  rw [← preserving_integral hpres (fun x : ℝ => x^2) (measurable_id.pow_const 2)] at hB
  exact h.trans hB

private theorem pos_second_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ) :
    (∫ x : ℝ, (max x 0)^2 ∂μ) = (∫ x : ℝ, x^2 ∂μ)/2 := by
  let f := fun x : ℝ => (max x 0)^2
  have hm : Measurable f := (measurable_id.max measurable_const).pow_const 2
  have hI : Integrable f μ := pos_integrable μ h₂
  have eq (x : ℝ) : x^2 = f x + f (-x) := by
    rcases le_total x 0 with h|h
    · simp [f,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    · simp [f,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  have he : (∫ x : ℝ, x^2 ∂μ) = ∫ x, f x + f (-x) ∂μ := integral_congr_ae (ae_of_all _ eq)
  rw [he,integral_add (f := f) (g := fun x => f (-x)) hI ((sym.integrable_comp hm.aestronglyMeasurable).mpr hI),
    preserving_integral sym f hm]
  change (∫ x, f x ∂μ) = _
  ring

/-- For symmetric iid entries the sharp endpoint exponent gains a factor
of 2 in the second moment of each independent column. -/
theorem symmetric_endpoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0 < n)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) :
    let f := fun b => |boardValue hn b|^(2*n)
    Integrable f (iidColumns μ n) ∧
      (∫ b, f b ∂iidColumns μ n) ≤ 2*((n * ∫ x : ℝ, x^2 ∂μ)/2)^n := by
  have hz : 2*n ≠ 0 := by omega
  let g := fun b => (max (boardValue hn b) 0)^(2*n)
  have hm : Measurable g := ((measurable_boardValue hn).max measurable_const).pow_const _
  have hg := (iid_positive_endpoint_moment μ hn h₂).1
  have hr := AtomlessValue.reflected_iid μ sym n
  have eq (b : BandLaw.Board n) : |boardValue hn b|^(2*n) = g b + g (RankGame.reflected b) := by
    rcases le_total (boardValue hn b) 0 with h|h
    · simp [g,RankGame.reflected_value,abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),hz]
    · simp [g,RankGame.reflected_value,abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),hz]
  refine ⟨(iid_absolute_endpoint_moment μ hn h₂).1,?_⟩
  change (∫ b, |boardValue hn b|^(2*n) ∂iidColumns μ n) ≤ _
  simp_rw [eq]
  rw [integral_add (f := g) (g := fun b => g (RankGame.reflected b)) hg
    ((hr.integrable_comp hm.aestronglyMeasurable).mpr hg),preserving_integral hr g hm,← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have H := positive_endpoint μ hn h₂
  rw [pos_second_half μ sym h₂,← mul_div_assoc] at H
  exact H

/-- Equal point masses at +1 and -1. -/
noncomputable def fairSigns : Measure ℝ :=
  (2:ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2:ℝ≥0∞)⁻¹ • Measure.dirac (-1)

instance : IsProbabilityMeasure fairSigns := by
  constructor
  simp [fairSigns,Measure.add_apply,Measure.smul_apply]
  simpa only [one_div] using ENNReal.add_halves (1:ℝ≥0∞)

private theorem fair_second : Integrable (fun x : ℝ => x^2) fairSigns := by
  apply (integrable_dirac (a := (1:ℝ)) (f := fun x : ℝ => x^2)).smul_measure
    (c := (2 : ℝ≥0∞)⁻¹) (by norm_num) |>.add_measure
  exact (integrable_dirac (a := (-1:ℝ)) (f := fun x : ℝ => x^2)).smul_measure (by norm_num)

theorem fairSigns_symmetric : MeasurePreserving (fun x : ℝ => -x) fairSigns fairSigns := by
  refine ⟨measurable_neg,?_⟩
  simp [fairSigns,Measure.map_add _ _ measurable_neg,Measure.map_smul,Measure.map_dirac measurable_neg,
    add_comm]

/-- An all-positive specified row has probability 2⁻ⁿ. On that event
the row player secures one, so the growing n-th moment of nV is already
at least (n/2)ⁿ for the fixed fair-sign law. -/
theorem fairSigns_growing_moment {n : ℕ} (hn : 0 < n) :
    ((n:ℝ)/2)^n ≤ ∫ b, |(n:ℝ)*boardValue hn b| ^n ∂iidColumns fairSigns n := by
  classical
  let i : Fin n := ⟨0,hn⟩
  let ν := Measure.pi fun _ : Fin n => fairSigns
  let P := iidColumns fairSigns n
  haveI : IsProbabilityMeasure P := by dsimp [P,iidColumns]; infer_instance
  let D := {x : Fin n → ℝ | x i = 1}
  let S := Set.univ.pi (fun _ : Fin n => D)
  have hD : MeasurableSet D := by
    change MeasurableSet ((fun x : Fin n → ℝ => x i) ⁻¹' {(1:ℝ)})
    exact (show Measurable (fun x : Fin n → ℝ => x i) from measurable_pi_apply i)
      (measurableSet_singleton _)
  have hS : MeasurableSet S := MeasurableSet.univ_pi (fun _ => hD)
  have ha : fairSigns {(1:ℝ)} = (2:ℝ≥0∞)⁻¹ := by
    norm_num [fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hDμ : ν D = (2:ℝ≥0∞)⁻¹ :=
    ((column_marginal fairSigns i).measure_preimage (measurableSet_singleton (1:ℝ)).nullMeasurableSet).trans ha
  have hmass : P.real S = ((1:ℝ)/2)^n := by
    change ((Measure.pi fun _ : Fin n => ν) (Set.univ.pi (fun _ => D))).toReal = _
    rw [Measure.pi_pi]
    simp [hDμ,one_div]
  have hb (b : BandLaw.Board n) (hb : b ∈ S) : 1 ≤ boardValue hn b := by
    obtain ⟨_,q,_,hq⟩ := boardValue_spec hn b
    apply weak_duality (p := pureAction i) _ hq
    refine ⟨isStrategy_pureAction i,fun j => ?_⟩
    have he : b j i = 1 := hb j (Set.mem_univ _)
    simp [colPay,pureAction,ite_mul,he]
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hm : Measurable (fun b => |boardValue hn b| ^n) :=
    ((continuous_abs.measurable.comp (measurable_boardValue hn)).pow_const n)
  have hep := (iid_absolute_endpoint_moment fairSigns hn fair_second).1
  have hl : Integrable (fun b => |boardValue hn b| ^n) P := by
    apply ((integrable_const (1:ℝ)).add hep).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro b
    have h0 := pow_nonneg (abs_nonneg (boardValue hn b)) n
    change ‖|boardValue hn b| ^n‖ ≤ 1 + |boardValue hn b| ^(2*n)
    rw [Real.norm_eq_abs,abs_of_nonneg h0,Nat.mul_comm 2 n,pow_mul]
    nlinarith [sq_nonneg (|boardValue hn b| ^n - 1/2)]
  have hi : Integrable (fun b => |(n:ℝ)*boardValue hn b| ^n) P := by
    simpa [abs_mul,abs_of_nonneg hn',mul_pow] using hl.const_mul ((n:ℝ)^n)
  have point (b : BandLaw.Board n) :
      S.indicator (fun _ => (n:ℝ)^n) b ≤ |(n:ℝ)*boardValue hn b| ^n := by
    by_cases hs : b ∈ S
    · rw [indicator_of_mem hs,abs_mul,abs_of_nonneg hn',mul_pow]
      have h1 : (1:ℝ) ≤ |boardValue hn b| := (hb b hs).trans (le_abs_self _)
      simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1 n) (pow_nonneg hn' n)
    · rw [indicator_of_not_mem hs]; positivity
  have hu := integral_mono ((integrable_const ((n:ℝ)^n)).indicator hS) hi point
  rw [integral_indicator_const _ hS,smul_eq_mul,hmass,← mul_pow] at hu
  convert hu using 2
  ring

end GameUniqueness.SymmetricEndpoint
