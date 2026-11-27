import MatrixGames.SubgaussianPayoffBounds
namespace GameUniqueness.PayoffLaws
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

/-- Geometric statement needed only for variance-one subgaussian inputs. -/
def unitExclusion := ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
  MeasurePreserving (fun x : ℝ => -x) ν ν →
  Integrable (fun x : ℝ => x^2) ν → (∫ x : ℝ, x^2 ∂ν)=1 →
  ∀ b : ℝ≥0, 0<b → HasSubgaussianMGF id b ν → FeasibleShape.exclusion ν

private theorem scale_pres (μ : Measure ℝ) (a : ℝ) :
    MeasurePreserving (a*·) μ (μ.map (a*·)) := ⟨measurable_const_mul _,rfl⟩

theorem scale_proxy (μ : Measure ℝ) {b : ℝ≥0} (sg : HasSubgaussianMGF id b μ) (a : ℝ) :
    HasSubgaussianMGF id (⟨a^2,sq_nonneg _⟩*b) (μ.map (a*·)) := by
  let pr := scale_pres μ a
  constructor
  · intro t
    apply (pr.integrable_comp (g:=fun x : ℝ => exp (t*id x))
      (measurable_const.mul measurable_id).exp.aestronglyMeasurable).mp
    simpa only [Function.comp_def,id_eq,mul_assoc] using sg.integrable_exp_mul (t*a)
  · intro t
    have H : mgf id (μ.map (a*·)) t = mgf id μ (t*a) := by
      rw [mgf,integral_map (measurable_const_mul a).aemeasurable
        (f:=fun x : ℝ => exp (t*id x)) (measurable_const.mul measurable_id).exp.aestronglyMeasurable,mgf]
      simp [mul_assoc]
    rw [H]
    apply (sg.mgf_le (t*a)).trans_eq
    congr 1; push_cast; ring

theorem exclusion_from_unit (all : unitExclusion) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0<σ)
    (var : (∫ x : ℝ, x^2 ∂μ)=σ^2) {b : ℝ≥0} (hb : 0<b) (sg : HasSubgaussianMGF id b μ) :
    FeasibleShape.exclusion μ := by
  let a := σ⁻¹
  have ha : 0<a := inv_pos.mpr hσ
  let ν := μ.map (a*·)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map (measurable_const_mul a).aemeasurable
  have pr := scale_pres μ a
  have neg : MeasurePreserving (fun x : ℝ => -x) ν ν := by
    refine ⟨measurable_neg,?_⟩
    change Measure.map Neg.neg (μ.map (a*·)) = μ.map (a*·)
    rw [Measure.map_map measurable_neg (measurable_const_mul a)]
    calc
      _ = μ.map ((a*·) ∘ Neg.neg) := by congr 1; ext x; simp
      _ = _ := by rw [←Measure.map_map (measurable_const_mul a) measurable_neg,sym.map_eq]
  have meas : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  have sqI : Integrable (fun x : ℝ => x^2) ν := (pr.integrable_comp meas.aestronglyMeasurable).mp
    (by simpa only [Function.comp_def,mul_pow] using h₂.const_mul (a^2))
  have val : (∫ x : ℝ, x^2 ∂ν)=1 := by
    rw [show ν=μ.map (a*·) from rfl,integral_map (measurable_const_mul a).aemeasurable meas.aestronglyMeasurable]
    simp_rw [mul_pow,integral_const_mul,var]
    dsimp [a]; field_simp
  have ex := all ν neg sqI val _ (mul_pos (show 0<(⟨a^2,sq_nonneg _⟩:ℝ≥0) from sq_pos_of_pos ha) hb) (scale_proxy μ sg a)
  have fin := scale_exclusion ν σ hσ ex
  have eqn : ν.map (σ*·) = μ := by
    dsimp [ν]
    rw [Measure.map_map (measurable_const_mul σ) (measurable_const_mul a)]
    convert Measure.map_id (μ:=μ) using 2; ext x; dsimp [a]; field_simp
  exact eqn ▸ fin

theorem second_of_proxy (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ≥0}
    (sg : HasSubgaussianMGF id b μ) : Integrable (fun x : ℝ => x^2) μ := by
  have es : integrableExpSet id μ=univ := eq_univ_of_forall sg.integrable_exp_mul
  simpa only [id_eq,sq_abs] using integrable_pow_abs_of_mem_interior_integrableExpSet (X:=id)
    (show 0∈interior (integrableExpSet id μ) by rw [es]; simp) 2

theorem second_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (h₂ : Integrable (fun x : ℝ => x^2) μ) : 0<∫ x : ℝ, x^2 ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg x) h₂).mpr
  have e : Function.support (fun x : ℝ => x^2) = ({0}:Set ℝ)ᶜ := by ext x; simp [Function.support]
  simp [e,measure_compl]

theorem atomless_limits_from_unit (all : unitExclusion) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {b : ℝ≥0} (hb : 0<b) (sg : HasSubgaussianMGF id b μ) :
    GameFluctuations.Limits μ (sqrt (∫ x : ℝ, x^2 ∂μ)) := by
  have h₂ := second_of_proxy μ sg
  have pos := second_pos μ h₂
  have var := (sq_sqrt pos.le).symm
  apply GameFluctuations.of_exclusion μ sym h₂ _ (sqrt_pos.mpr pos) var
    (by rw [atomMass_zero]; simp)
  exact exclusion_from_unit all μ sym h₂ _ (sqrt_pos.mpr pos) var hb sg

/-- All bounded symmetric density laws, including class A. -/
theorem bounded_density_from_unit (all : unitExclusion) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (ac : μ ≪ volume)
    (B : ℝ≥0) (hB : 0<B) (bounded : ∀ᵐ x : ℝ ∂μ, |x|≤(B:ℝ)) :
    GameFluctuations.Limits μ (sqrt (∫ x : ℝ, x^2 ∂μ)) := by
  haveI : NoAtoms μ := ⟨fun x => ac (measure_singleton x)⟩
  exact atomless_limits_from_unit all μ sym (sq_pos_of_pos hB) (bounded_proxy μ sym B hB bounded)

/-- Independent positive Gaussian noise added to arbitrary symmetric bounded
payoffs, including discrete inputs (class B). -/
theorem gaussian_noise_from_unit (all : unitExclusion) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (sym : MeasurePreserving (fun x : ℝ => -x) ν ν) (B : ℝ≥0) (hB : 0<B)
    (bounded : ∀ᵐ x : ℝ ∂ν, |x|≤(B:ℝ)) (η : ℝ) (hη : 0<η) :
    let μ := SmoothedTightWitness.smoothed ν η
    GameFluctuations.Limits μ (sqrt (∫ x : ℝ, x^2 ∂μ)) := by
  letI := SmoothedTightWitness.smoothed_noAtoms ν hη.ne'
  exact atomless_limits_from_unit all _ (SmoothedTightWitness.smoothed_symmetric ν sym η)
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hB) (zero_le _))
    (smoothed_proxy ν (bounded_proxy ν sym B hB bounded) η)

end GameUniqueness.PayoffLaws
