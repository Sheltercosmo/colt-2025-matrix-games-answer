import MatrixGames.EquilibriumCertificates.AdmissibleObservationSmoothing
import MatrixGames.EquilibriumCertificates.SmoothedAdaptiveObservations
import MatrixGames.EquilibriumCertificates.SubgaussianTransportBounds

/-! # Calibration of an observation oracle before finite discretization

Plain uniform smoothing increases the noise proxy. A second, admissible
smoothing preserves it by contracting about the unknown mean in the comparison
experiment. Every adaptive decision event at horizon N changes in probability
by at most N times r/(2η). Only the plain smoothing is applied to actual data.
-/

namespace GameUniqueness.EquilibriumCertificates.UniformSmoothing
open MeasureTheory ProbabilityTheory Real AdaptiveExperiment BlockContrast
open MatrixGames.EquilibriumCertificates.NoiseApproximation
open scoped ENNReal NNReal
noncomputable section

theorem centered_law {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ} {c : ℝ≥0}
    (sg : HasSubgaussianMGF (fun x : ℝ => x-v) c μ) :
    HasSubgaussianMGF id c (μ.map (fun x => x-v)) := by
  have mv : Measurable (fun x : ℝ => x-v) := measurable_id.sub_const _
  constructor
  · intro t
    rw [integrable_map_measure (measurable_const.mul measurable_id).exp.aestronglyMeasurable mv.aemeasurable]
    exact sg.integrable_exp_mul t
  · intro t
    rw [mgf_map mv.aemeasurable (measurable_const.mul measurable_id).exp.aestronglyMeasurable]
    exact sg.mgf_le t

theorem centered_first {μ : Measure ℝ} {v : ℝ} {c : ℝ≥0}
    (sg : HasSubgaussianMGF (fun x : ℝ => x-v) c μ) : Integrable (fun x : ℝ => x-v) μ := by
  simpa using integrable_pow_of_integrable_exp_mul (by norm_num : (1:ℝ)≠0)
    (sg.integrable_exp_mul 1) (sg.integrable_exp_mul (-1)) 1

def contraction (η r : ℝ) := sqrt (1-r^2/η^2)

theorem raw_to_contracted {μ : Measure ℝ} [IsProbabilityMeasure μ] {v η r : ℝ} (hr : 0<r)
    (small : r<η) (sg : HasSubgaussianMGF (fun x : ℝ => x-v) (sqNN η) μ) :
    TestBound (smoothedLaw μ id r) (smoothedLaw μ (contracted v (contraction η r)) r)
      (ENNReal.ofReal (r/(2*η))) := by
  let k := contraction η r
  have ep := hr.trans small
  have ks : k^2=1-r^2/η^2 := sq_sqrt (sub_nonneg.mpr ((div_le_one (sq_pos_of_pos ep)).mpr ((sq_le_sq₀ hr.le ep.le).mpr small.le)))
  have kn : 0≤k := sqrt_nonneg _
  have ku : k≤1 := by nlinarith [show 0≤r^2/η^2 by positivity]
  have shrink : (1-k)*η≤r^2/η := by
    apply (le_div_iff₀ ep).mpr
    have ident : (1-k^2)*η^2=r^2 := by rw [ks]; field_simp
    nlinarith [mul_nonneg (mul_nonneg kn (sub_nonneg.mpr ku)) (sq_nonneg η)]
  have mm : Measurable (fun x : ℝ => x-v) := measurable_id.sub_const _
  letI : IsProbabilityMeasure (μ.map (fun x => x-v)) := isProbabilityMeasure_map mm.aemeasurable
  have absMean := proxy_absolute_mean (centered_law sg)
  rw [integral_map (f:=fun x : ℝ => |x|) mm.aemeasurable (show Measurable (fun x : ℝ => |x|) from measurable_id.abs).aestronglyMeasurable] at absMean
  change (∫ x,|x-v| ∂μ)≤sqrt (η^2) at absMean
  rw [sqrt_sq ep.le] at absMean
  have disp (x : ℝ) : |id x-contracted v k x|=(1-k)*|x-v| := by
    rw [show id x-contracted v k x=(1-k)*(x-v) by dsimp [contracted]; ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr ku)]
  have int := ((centered_first sg).abs.const_mul (1-k)).congr (Filter.Eventually.of_forall (fun x => (disp x).symm))
  have cost : (∫ x,|id x-contracted v k x| ∂μ)≤r^2/η := by
    simp_rw [disp]; rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left absMean (sub_nonneg.mpr ku)).trans shrink
  have eq : (r^2/η)/(2*r)=r/(2*η) := by field_simp; ring
  rw [←eq]
  exact smoothed_test_bound measurable_id (by unfold contracted; fun_prop) int hr cost

variable {n m : ℕ} {A : Fin n→Fin m→ℝ} {η r : ℝ}

def admissibleCells (E : CellLaws A (sqNN η)) (hr : 0<r) (small : r<η) :
    CellLaws A (sqNN η) where
  marginal u := smoothedLaw (E.marginal u) (contracted (A u.1 u.2) (contraction η r)) r
  probability u := by
    letI := E.probability u
    letI := jitter_probability hr
    apply isProbabilityMeasure_map
    exact (show Measurable (fun z : ℝ×ℝ => contracted (A u.1 u.2) (contraction η r) z.1+z.2) by unfold contracted; fun_prop).aemeasurable
  mean u := by letI := E.probability u; exact (admissible_smoothing hr small (E.mean u) (E.proxy u)).1
  proxy u := by letI := E.probability u; exact (admissible_smoothing hr small (E.mean u) (E.proxy u)).2

private theorem no_contraction (v : ℝ) : contracted v 1=id := by funext x; dsimp [contracted]; ring

def rawCells (E : CellLaws A (sqNN η)) (hr : 0<r) : CellLaws A (sqNN η+sqNN r) where
  marginal u := smoothedLaw (E.marginal u) id r
  probability u := by
    letI := E.probability u
    letI := jitter_probability hr
    exact isProbabilityMeasure_map (measurable_fst.add (measurable_snd (β:=ℝ))).aemeasurable
  mean u := by
    letI := E.probability u
    have hi : Integrable id (E.marginal u) := ((centered_first (E.proxy u)).add (integrable_const (A u.1 u.2))).congr (Filter.Eventually.of_forall fun _ => by simp [id])
    simpa only [no_contraction] using contracted_mean hr hi (E.mean u) 1
  proxy u := by
    letI := E.probability u
    simpa [no_contraction,sqNN] using contracted_proxy hr (E.proxy u) 1

theorem calibrated_history (P : Rule n m) (E : CellLaws A (sqNN η)) (hr : 0<r) (small : r<η)
    (N : ℕ) {S : Set Past} (ms : MeasurableSet S) :
    (law (rawCells E hr)) ((fun w => atStage P w N) ⁻¹' S) ≤
    (law (admissibleCells E hr small)) ((fun w => atStage P w N) ⁻¹' S)+N*ENNReal.ofReal (r/(2*η)) := by
  apply adaptive_event_bound P _ _ _ N ms
  intro u
  letI := E.probability u
  exact raw_to_contracted hr small (E.proxy u)

end
end GameUniqueness.EquilibriumCertificates.UniformSmoothing
