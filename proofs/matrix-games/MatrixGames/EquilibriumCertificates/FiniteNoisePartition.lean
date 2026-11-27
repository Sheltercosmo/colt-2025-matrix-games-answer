import MatrixGames.EquilibriumCertificates.FiniteConditionalMeans
import Mathlib.Probability.ConditionalProbability

/-! # Conditioning on a finite observation partition

The original measure is the mixture of its conditional probabilities.
Empty cells carry a harmless default probability law. Keeping the original
sample space in every component allows an explicit coupling with a later
discrete approximation, even when the original law has atoms.
-/

namespace GameUniqueness.EquilibriumCertificates.FiniteNoisePartition
open MeasureTheory ProbabilityTheory ConditionalAtoms Set Finset
open scoped BigOperators NNReal ENNReal
noncomputable section

variable {I Ω : Type*} [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {k : Ω→I}

def weight (μ : Measure Ω) (k : Ω→I) (i : I) : ℝ≥0 := (μ (k ⁻¹' {i})).toNNReal

def component (μ : Measure Ω) (k : Ω→I) (base : Ω) (i : I) :=
  if μ (k ⁻¹' {i})=0 then Measure.dirac base else ProbabilityTheory.cond μ (k ⁻¹' {i})

omit [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I] in
theorem component_probability (base : Ω) (i : I) : IsProbabilityMeasure (component μ k base i) := by
  unfold component
  split
  · infer_instance
  · exact cond_isProbabilityMeasure ‹_›

omit [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I] [IsProbabilityMeasure μ] in
theorem component_integrable (base : Ω) (i : I) {f : Ω→ℝ} (hi : Integrable f μ)
    (mf : Measurable f) : Integrable f (component μ k base i) := by
  unfold component
  split
  · exact (integrable_dirac' mf.stronglyMeasurable)
  · unfold ProbabilityTheory.cond
    exact hi.restrict.smul_measure (by simpa using ‹μ (k ⁻¹' {i})≠0›)

theorem full_weight (mk : Measurable k) : ∑ i,weight μ k i=1 := by
  apply NNReal.eq
  push_cast
  change (∑ i,μ.real (k ⁻¹' {i}))=1
  simpa using sum_measureReal_preimage_singleton (μ:=μ) (univ : Finset I) (fun i _ => mk (measurableSet_singleton i))

theorem decompose (mk : Measurable k) (base : Ω) : mix (weight μ k) (component μ k base)=μ := by
  apply Eq.trans _ (sum_meas_smul_cond_fiber mk μ)
  apply sum_congr rfl
  intro i _
  change (weight μ k i:ℝ≥0∞) • component μ k base i=μ (k ⁻¹' {i}) • _
  rw [weight,ENNReal.coe_toNNReal (measure_ne_top μ (k ⁻¹' {i}))]
  unfold component
  split
  · simp_all
  · rfl

omit [IsProbabilityMeasure μ] in
theorem component_fiber (mk : Measurable k) (base : Ω) {i : I} (hi : weight μ k i≠0) :
    ∀ᵐ w ∂component μ k base i,k w=i := by
  have nz : μ (k ⁻¹' {i})≠0 := by intro e; exact hi (by simp [weight,e])
  rw [component,if_neg nz]
  exact ae_cond_mem (μ:=μ) (mk (measurableSet_singleton i))

/-- Conditional means of a bounded variable remain in the same bounded
interval. Within a cell of radius `h`, they approximate it within `2h`. -/
theorem center_error (mk : Measurable k) (base : Ω) {Y : Ω→ℝ} (my : Measurable Y)
    (ref : I→ℝ) {B h : ℝ} (bound : ∀ w,|Y w|≤B) (close : ∀ w,|Y w-ref (k w)|≤h) :
    let v := fun i => ∫ w,Y w ∂component μ k base i
    (∀ i,|v i|≤B) ∧
      ∀ i,weight μ k i≠0 → ∀ᵐ w ∂component μ k base i,|Y w-v i|≤2*h := by
  let ν := component μ k base
  letI (i : I) : IsProbabilityMeasure (ν i) := component_probability base i
  have yi i : Integrable Y (ν i) := (integrable_const B).mono' my.aestronglyMeasurable
    (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using bound w)
  constructor
  · intro i
    apply abs_integral_le_integral_abs.trans
    exact (integral_mono (yi i).abs (integrable_const B) bound).trans_eq (by simp [ν])
  · intro i hi
    have fiber := component_fiber mk base hi
    have diff : ∀ᵐ w ∂ν i, |Y w-ref i|≤h := fiber.mono (fun w hw => by simpa [hw] using close w)
    have idf := (yi i).sub (integrable_const (ref i))
    have ctr : |(∫ w,Y w ∂ν i)-ref i|≤h := by
      have ie : (∫ w,Y w-ref i ∂ν i)=(∫ w,Y w ∂ν i)-ref i := by
        rw [integral_sub (yi i) (integrable_const _),integral_const]; simp
      rw [←ie]
      exact abs_integral_le_integral_abs.trans ((integral_mono_ae idf.abs (integrable_const h) diff).trans_eq (by simp))
    filter_upwards [diff] with w hw
    have d := abs_add_le (Y w-ref i) (ref i-∫ w,Y w ∂ν i)
    rw [sub_add_sub_cancel,abs_sub_comm (ref i)] at d
    change |Y w-∫ w,Y w ∂ν i|≤_
    linarith

theorem barycentric_moments (mk : Measurable k) (base : Ω) {Y : Ω→ℝ} (my : Measurable Y)
    {B : ℝ} (bound : ∀ w,|Y w|≤B) {c : ℝ≥0} (sg : HasSubgaussianMGF Y c μ) :
    let v := fun i => ∫ w,Y w ∂component μ k base i
    (∑ i,(weight μ k i:ℝ)*v i) = (∫ w,Y w ∂μ) ∧
      ∀ t : ℝ,(∑ i,(weight μ k i:ℝ)*Real.exp (t*v i)) ≤ Real.exp ((c:ℝ)*t^2/2) := by
  let ν := component μ k base
  letI (i : I) : IsProbabilityMeasure (ν i) := component_probability base i
  have yi i : Integrable Y (ν i) := (integrable_const B).mono' my.aestronglyMeasurable
    (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using bound w)
  have ei (i : I) (t : ℝ) : Integrable (fun w => Real.exp (t*Y w)) (ν i) := by
    apply (integrable_const (Real.exp (|t| * B))).mono' ((measurable_const.mul my).exp).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (bound w) (abs_nonneg _)))
  constructor
  · exact (mix_integral (weight μ k) ν yi).symm.trans (congrArg (fun m : Measure Ω => ∫ w,Y w ∂m) (decompose mk base))
  · intro t
    have j (i : I) : Real.exp (t*∫ w,Y w ∂ν i)≤∫ w,Real.exp (t*Y w) ∂ν i := by
      have j := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ => Set.mem_univ _) ((yi i).const_mul t) (ei i t)
      change Real.exp (∫ w,t*Y w ∂ν i) ≤ ∫ w,Real.exp (t*Y w) ∂ν i at j
      rwa [integral_const_mul] at j
    apply (sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (j i) (weight μ k i).coe_nonneg)).trans
    rw [←mix_integral (weight μ k) ν (fun i => ei i t), show mix (weight μ k) ν=μ from decompose mk base]
    exact sg.mgf_le t

end
end GameUniqueness.EquilibriumCertificates.FiniteNoisePartition
