import MatrixGames.SublinearGaussianMasks
import Mathlib.Probability.Moments.MGFAnalytic

/-! The actual independent Gaussian coordinates in the auxiliary problem.
The dimension-dependent deleted set may depend on the observed coordinates. -/
open ProbabilityTheory MeasureTheory Real Filter Finset
open scoped NNReal BigOperators Topology
namespace GameUniqueness.GaussianBridge

theorem gaussian_second :
    Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) ∧
    (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  let γ := gaussianReal 0 1
  have mf (t : ℝ) : mgf id γ t = exp (t^2/2) := by
    simpa only [zero_mul,zero_add,NNReal.coe_one,one_mul] using
      (mgf_gaussianReal (μ := 0) (v := 1) (X := id) (Measure.map_id (μ := γ)) t)
  have es : integrableExpSet id γ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    apply Integrable.of_integral_ne_zero
    exact (mf t).trans_ne (Real.exp_ne_zero _)
  have er : 0 ∈ interior (integrableExpSet id γ) := by simp [es]
  refine ⟨integrable_pow_of_mem_interior_integrableExpSet er 2,?_⟩
  have deriv₁ (t : ℝ) : HasDerivAt (fun t : ℝ => exp (t^2/2)) (exp (t^2/2)*t) t := by
    convert (((hasDerivAt_id t).pow 2).div_const 2).exp using 1
    simp
  have d := iteratedDeriv_mgf_zero er 2
  change iteratedDeriv 2 (mgf id γ) 0 = ∫ x : ℝ, x^2 ∂γ at d
  rw [←d,funext mf,iteratedDeriv_succ,iteratedDeriv_one,funext fun t => (deriv₁ t).deriv]
  have h := ((deriv₁ 0).mul (hasDerivAt_id (0:ℝ))).deriv
  simpa using h

theorem gaussian_neg : MeasurePreserving (fun x : ℝ => -x)
    (gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨measurable_neg,?_⟩
  simpa using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))

/-- The squared length of a negative standard Gaussian coordinate has
mean one half, in the precise normalization used in the auxiliary problem. -/
theorem negative_square :
    Integrable (fun x : ℝ => (max (-x) 0)^2) (gaussianReal 0 1) ∧
    (∫ x : ℝ, (max (-x) 0)^2 ∂gaussianReal 0 1) = 1/2 := by
  let γ := gaussianReal 0 1
  let t := fun x : ℝ => (max (-x) 0)^2
  have tm : Measurable t := (measurable_neg.max measurable_const).pow_const _
  have ti : Integrable t γ := by
    apply gaussian_second.1.mono' tm.aestronglyMeasurable
    apply ae_of_all
    intro x
    rcases le_total x 0 with hx|hx
    · simp [t,abs_sq,max_eq_left (neg_nonneg.mpr hx)]
    · simp [t,max_eq_right (neg_nonpos.mpr hx),sq_nonneg]
  refine ⟨ti,?_⟩
  have rev : Integrable (fun x => t (-x)) γ :=
    (gaussian_neg.integrable_comp tm.aestronglyMeasurable).2 ti
  have sym : (∫ x, t (-x) ∂γ) = ∫ x, t x ∂γ := by
    rw [← integral_map measurable_neg.aemeasurable tm.aestronglyMeasurable,gaussian_neg.map_eq]
  have sum : (∫ x, t x + t (-x) ∂γ) = 1 := by
    rw [←gaussian_second.2]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    rcases le_total x 0 with hx|hx
    · simp [t,max_eq_left (neg_nonneg.mpr hx),max_eq_right hx]
    · simp [t,max_eq_right (neg_nonpos.mpr hx),max_eq_left hx]
  rw [integral_add ti rev,sym] at sum
  change (∫ x, t x ∂γ) = _
  linarith

/-- Actual auxiliary Gaussian directions after an arbitrary data-dependent
sublinear deletion converge against every fixed Lipschitz test to
`sqrt 2 * max(G,0)`. The expression before testing is the normalized
zero-padded vector, multiplied by the square root of the sample size. -/
theorem gaussian_masked_direction {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : ℕ → Ω → ℝ)
    (hi : Pairwise fun i j => IndepFun (G i) (G j) P)
    (hG : ∀ i, MeasurePreserving (G i) P (gaussianReal 0 1))
    {L : ℝ≥0} (f : ℝ → ℝ) (hf : LipschitzWith L f) :
    let X := fun i ω => max (-G i ω) 0
    ∀ᵐ ω ∂P, ∀ S : ℕ → Finset ℕ, (∀ n, S n ⊆ range n) →
      Tendsto (fun n => ((S n).card : ℝ)/n) atTop (𝓝 0) →
      let A := fun n => sqrt ((∑ j ∈ range n, (X j ω)^2-∑ j ∈ S n, (X j ω)^2)/n)
      Tendsto (fun n => (∑ j ∈ range n, f ((if j ∈ S n then 0 else X j ω)/A n))/n)
        atTop (𝓝 (∫ z : ℝ, f (sqrt 2*max z 0) ∂gaussianReal 0 1)) := by
  intro X
  let z := fun x : ℝ => max (-x) 0
  have zm : Measurable z := measurable_neg.max measurable_const
  have sm : Measurable (fun x => (z x)^2) := zm.pow_const 2
  have hI : Integrable (fun ω => (X 0 ω)^2) P :=
    ((hG 0).integrable_comp sm.aestronglyMeasurable).2 negative_square.1
  have hsq : (∫ ω, (X 0 ω)^2 ∂P) = 1/2 := by
    change (∫ ω, (z (G 0 ω))^2 ∂P) = _
    rw [←integral_map (f := fun x => (z x)^2) (hG 0).measurable.aemeasurable sm.aestronglyMeasurable,
      (hG 0).map_eq]
    exact negative_square.2
  have hd (i : ℕ) : IdentDistrib (G i) (G 0) P P := ⟨(hG i).measurable.aemeasurable,
    (hG 0).measurable.aemeasurable,(hG i).map_eq.trans (hG 0).map_eq.symm⟩
  have hx := masked_direction_test P X (fun _ _ => le_max_right _ _) hI
    (fun _ _ hij => (hi hij).comp zm zm) (fun i => (hd i).comp zm)
    (by rw [hsq]; norm_num) f hf
  have tgt : (∫ ω, f (X 0 ω/sqrt (∫ w, (X 0 w)^2 ∂P)) ∂P) =
      ∫ x, f (sqrt 2*max x 0) ∂gaussianReal 0 1 := by
    rw [hsq,Real.sqrt_div (by norm_num),Real.sqrt_one]
    change (∫ ω, f (z (G 0 ω)/(1/sqrt 2)) ∂P) = _
    have fm : Measurable (fun x : ℝ => f (z x/(1/sqrt 2))) :=
      hf.continuous.measurable.comp (zm.div_const _)
    rw [←integral_map (f := fun x => f (z x/(1/sqrt 2))) (hG 0).measurable.aemeasurable
      fm.aestronglyMeasurable,(hG 0).map_eq]
    have fm' : Measurable (fun x : ℝ => f (sqrt 2*max x 0)) :=
      hf.continuous.measurable.comp (measurable_const.mul (measurable_id.max measurable_const))
    simp only [div_div_eq_mul_div,mul_one_div,div_one,one_div,div_inv_eq_mul,z]
    conv_rhs =>
      rw [←gaussian_neg.map_eq,integral_map measurable_neg.aemeasurable fm'.aestronglyMeasurable]
    congr 1
    funext x
    rw [mul_comm]
  simpa only [tgt] using hx

end GameUniqueness.GaussianBridge
