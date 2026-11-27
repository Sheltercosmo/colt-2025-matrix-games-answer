import MatrixGames.AuxiliaryEnergyThreshold
import MatrixGames.FiniteVarianceApproximation
import MatrixGames.HybridDirectionExclusion
import MatrixGames.UniformSubgaussianCalibration

/-! Transfer the positive auxiliary margin from every sufficiently large
bounded approximation to the fixed original finite-variance law. -/
namespace GameUniqueness.FiniteVarianceGeometry
open MeasureTheory ProbabilityTheory Real Residual AuxiliaryRowEnergy GaussianColumnEvent
open FiniteVarianceApproximation HeavyAuxiliaryGain Filter
open scoped Topology NNReal BigOperators

theorem uniform_gain_of_calibration (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (unit : (∫ x : ℝ,x^2 ∂μ)=1)
    (input : ∀ q : ℝ, q<1/2 → ∃ D>0, ∀ᶠ R : ℕ in atTop,
      ∀ (J : Type) [Fintype J] (w : Option J → ℝ), energy w=1 →
        q ≤ ∫ r, (Shape.clip D (dot r w))^2 ∂Measure.pi (mixedLaw (approxLaw μ R))) :
    uniformGain μ := by
  intro η hη
  let ε := min η 2
  have he : 0<ε := lt_min hη (by norm_num)
  have he' : ε≤2 := min_le_right .. 
  let k := sqrt (1/2)
  let t := k-k*ε^2/64
  let a := k*ε^2/16
  have C := constants he he'
  change 0<t ∧ t<k ∧ 0<a ∧ a<t at C
  have gap : t^2<1/2 := by
    have h := pow_lt_pow_left₀ C.2.1 C.1.le (by decide : 2≠0)
    have eqn : k^2=1/2 := sq_sqrt (by norm_num)
    exact h.trans_eq eqn
  let q := (t^2+1/2)/2
  have hq : t^2<q := by dsimp [q]; linarith
  obtain ⟨D,dp,avg⟩ := input q (by dsimp [q]; linarith)
  let e := a/(2*t)
  let L := D/t+e
  let K := ((⌈(D/t)/e⌉₊+1:ℕ):ℝ)
  let m := a/4
  have epos : 0<e := div_pos C.2.2.1 (mul_pos (by norm_num) C.1)
  have Lpos : 0<L := add_pos (div_pos dp C.1) epos
  have Kpos : 0<K := by dsimp only [K]; positivity
  have mpos : 0<m := div_pos C.2.2.1 (by norm_num)
  refine ⟨m/2,half_pos mpos,L,Lpos,?_⟩
  filter_upwards [avg,(scale_tendsto μ h₂ unit).eventually_const_lt (show (0:ℝ)<1 by norm_num)] with R cal hr
  let ν := approxLaw μ R
  have pr := approx_proxy μ sym R
  obtain ⟨b,_,sg⟩ := pr
  have third := PayoffLaws.third_of_proxy ν sg
  have sqI := (SmoothMinimax.lower_moments ν third).2
  have lp : MemLp id 2 ν := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr sqI
  have normed := standardized μ R hr
  have cut := calibrated_cut ν lp normed hq dp cal
  have aux : GridGains ν ε L K m := fixed_cut ν (lp.integrable one_le_two) he he' dp cut
  exact HybridGameLimit.masked_gain_at ν third (PayoffLaws.mean_zero ν (approx_symmetric μ sym R)) normed
    he (min_le_left ..) Lpos Kpos mpos aux

theorem scale_from_unit
    (all : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      MeasurePreserving (fun x : ℝ => -x) ν ν → Integrable (fun x : ℝ => x^2) ν →
      (∫ x : ℝ,x^2 ∂ν)=1 → FeasibleShape.exclusion ν)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0<σ)
    (var : (∫ x : ℝ, x^2 ∂μ)=σ^2) : FeasibleShape.exclusion μ := by
  let a := σ⁻¹
  let ν := μ.map (a*·)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map (measurable_const_mul a).aemeasurable
  have pr : MeasurePreserving (a*·) μ ν := ⟨measurable_const_mul _,rfl⟩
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
    simp_rw [mul_pow,integral_const_mul,var]; dsimp [a]; field_simp
  have fin := PayoffLaws.scale_exclusion ν σ hσ (all ν neg sqI val)
  have eqn : ν.map (σ*·) = μ := by
    dsimp [ν]
    rw [Measure.map_map (measurable_const_mul σ) (measurable_const_mul a)]
    convert Measure.map_id (μ:=μ) using 2; ext x; dsimp [a]; field_simp
  exact eqn ▸ fin

/-- Geometric exclusion for a standardized symmetric finite-variance law.
The fixed clipping level is obtained from the actual entry law. -/
theorem unit_exclusion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (unit : (∫ x : ℝ,x^2 ∂μ)=1) :
    FeasibleShape.exclusion μ :=
  exclusion_of_uniform_gain μ sym h₂ unit (uniform_gain_of_calibration μ sym h₂ unit
    (UniformCalibration.eventual_calibrated μ sym h₂ unit))

/-- Exponentially unlikely separated feasible directions on the original
iid board, for every centered symmetric law of finite positive variance. -/
theorem exclusion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ, x^2 ∂μ)=σ^2) : FeasibleShape.exclusion μ :=
  scale_from_unit (fun ν _ => unit_exclusion ν) μ sym h₂ σ hσ var

end GameUniqueness.FiniteVarianceGeometry
