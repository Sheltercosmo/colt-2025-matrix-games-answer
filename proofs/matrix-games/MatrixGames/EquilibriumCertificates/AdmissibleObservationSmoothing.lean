import MatrixGames.EquilibriumCertificates.UniformObservationSmoothing
import MatrixGames.EquilibriumCertificates.WeightedBlockContrast
import MatrixGames.BoundedDifferences
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! # Smoothing a payoff observation at its original variance proxy

An independent uniform perturbation costs its squared radius in proxy.
Contracting the centered observation first pays this cost exactly and
keeps the original mean, even for discrete or asymmetric inputs.
-/

namespace GameUniqueness.EquilibriumCertificates.UniformSmoothing
open MeasureTheory ProbabilityTheory Real Set BlockContrast
open scoped NNReal ENNReal
noncomputable section

theorem jitter_mean {r : ℝ} (hr : 0<r) : (∫ z : ℝ,z ∂jitter r)=0 := by
  rw [jitter,integral_smul_measure]
  rw [←intervalIntegral.integral_of_le (show -r≤r by linarith),integral_id]
  simp

private theorem jitter_bound {r : ℝ} : ∀ᵐ x ∂jitter r,|x|≤r := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=-r) (b:=r))] with x hx
  exact abs_le.mpr ⟨hx.1.le,hx.2⟩

theorem jitter_proxy {r : ℝ} (hr : 0<r) : HasSubgaussianMGF id (sqNN r) (jitter r) := by
  letI := jitter_probability hr
  let f (x : ℝ) := max (-r) (min r x)
  have mf : Measurable f := by dsimp [f]; fun_prop
  have bd (x : ℝ) : |f x|≤r := abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have eq : f=ᵐ[jitter r] id := by
    filter_upwards [jitter_bound (r:=r)] with x hx
    rw [abs_le] at hx
    simp [f,min_eq_right hx.2,max_eq_right hx.1]
  have zero := (integral_congr_ae eq).trans (jitter_mean hr)
  apply HasSubgaussianMGF.congr (X:=f) _ eq
  constructor
  · intro t
    apply (integrable_const (exp (|t| * r))).mono' (measurable_const.mul mf).exp.aestronglyMeasurable
    apply ae_of_all; intro x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bd x) (abs_nonneg _))
  · intro t
    simpa [mgf,sqNN,mul_pow] using BoundedDifferences.bounded_centered_mgf (jitter r) f mf hr bd zero t

def contracted (v k x : ℝ) := v+k*(x-v)

theorem contracted_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {v r : ℝ} (hr : 0<r)
    (hi : Integrable id μ) (mean : ∫ x : ℝ,x ∂μ=v) (k : ℝ) :
    (∫ z : ℝ,z ∂smoothedLaw μ (contracted v k) r)=v := by
  letI := jitter_probability hr
  have ix : Integrable (contracted v k) μ := (integrable_const _).add ((hi.sub (integrable_const v)).const_mul k)
  have iz : Integrable id (jitter r) := (integrable_const r).mono' measurable_id.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs,id_eq] using jitter_bound (r:=r))
  have mx : Measurable (contracted v k) := by unfold contracted; fun_prop
  have mv : Measurable (fun z : ℝ×ℝ => contracted v k z.1+z.2) := (mx.comp measurable_fst).add measurable_snd
  rw [smoothedLaw,integral_map (f:=fun x : ℝ => x) mv.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable]
  have int₁ : Integrable (fun z : ℝ×ℝ => contracted v k z.1) (μ.prod (jitter r)) := by
    simpa using ix.mul_prod (integrable_const (μ:=jitter r) (1:ℝ))
  have int₂ : Integrable (fun z : ℝ×ℝ => z.2) (μ.prod (jitter r)) := by
    simpa using (integrable_const (μ:=μ) (1:ℝ)).mul_prod iz
  rw [integral_add int₁ int₂,integral_fun_fst (contracted v k),integral_fun_snd (fun x : ℝ => x),jitter_mean hr]
  simp only [measureReal_univ_eq_one,one_smul,add_zero]
  change (∫ x,v+k*(x-v) ∂μ)=v
  have hcen : Integrable (fun x : ℝ => x-v) μ := hi.sub (integrable_const _)
  rw [integral_add (integrable_const _) (hcen.const_mul _),integral_const_mul,integral_sub (show Integrable (fun x : ℝ => x) μ from hi) (integrable_const _)]
  simp [mean]

theorem contracted_proxy {μ : Measure ℝ} [IsProbabilityMeasure μ] {v r : ℝ} (hr : 0<r)
    {c : ℝ≥0} (sg : HasSubgaussianMGF (fun x : ℝ => x-v) c μ) (k : ℝ) :
    HasSubgaussianMGF (fun x : ℝ => x-v) (sqNN k*c+sqNN r) (smoothedLaw μ (contracted v k) r) := by
  letI := jitter_probability hr
  let f (z : ℝ×ℝ) := contracted v k z.1+z.2
  have mf : Measurable f := by dsimp [f,contracted]; fun_prop
  have factor (t : ℝ) (z : ℝ×ℝ) : exp (t*(f z-v))=exp ((t*k)*(z.1-v))*exp (t*z.2) := by
    rw [←exp_add]; congr 1; dsimp [f,contracted]; ring
  have jm := jitter_proxy hr
  constructor
  · intro t
    rw [smoothedLaw,integrable_map_measure (show Measurable (fun x : ℝ => exp (t*(x-v))) by fun_prop).aestronglyMeasurable mf.aemeasurable]
    simpa only [Function.comp_def,factor,id_eq] using (sg.integrable_exp_mul (t*k)).mul_prod (jm.integrable_exp_mul t)
  · intro t
    change mgf _ ((μ.prod (jitter r)).map f) t≤_
    rw [mgf,integral_map mf.aemeasurable (show Measurable (fun x : ℝ => exp (t*(x-v))) by fun_prop).aestronglyMeasurable]
    change (∫ z,exp (t*(f z-v)) ∂μ.prod (jitter r))≤_
    simp_rw [factor]
    rw [integral_prod_mul (fun x : ℝ => exp ((t*k)*(x-v))) (fun x : ℝ => exp (t*x))]
    have h := mul_le_mul (sg.mgf_le (t*k)) (jm.mgf_le t) (mgf_nonneg (μ:=jitter r) (X:=id)) (exp_pos _).le
    apply h.trans_eq
    rw [←exp_add]; congr 1
    simp [sqNN]; ring

/-- The reduction factor is chosen so the new observation has exactly
the same variance-proxy guarantee as the raw observation. -/
theorem admissible_smoothing {μ : Measure ℝ} [IsProbabilityMeasure μ] {v η r : ℝ}
    (hr : 0<r) (small : r<η) (mean : ∫ x : ℝ,x ∂μ=v)
    (sg : HasSubgaussianMGF (fun x : ℝ => x-v) (sqNN η) μ) :
    let k := sqrt (1-r^2/η^2)
    let ν := smoothedLaw μ (contracted v k) r
    (∫ x : ℝ,x ∂ν)=v ∧ HasSubgaussianMGF (fun x : ℝ => x-v) (sqNN η) ν := by
  let k := sqrt (1-r^2/η^2)
  have he := hr.trans small
  have k2 : k^2=1-r^2/η^2 := sq_sqrt (sub_nonneg.mpr ((div_le_one (sq_pos_of_pos he)).mpr ((sq_le_sq₀ hr.le he.le).mpr small.le)))
  have gi : Integrable (fun x : ℝ => x-v) μ := by
    simpa using integrable_pow_of_integrable_exp_mul (by norm_num : (1:ℝ)≠0)
      (sg.integrable_exp_mul 1) (sg.integrable_exp_mul (-1)) 1
  have hi : Integrable id μ := (gi.add (integrable_const v)).congr (Filter.Eventually.of_forall fun _ => by simp [id])
  refine ⟨contracted_mean hr hi mean k,?_⟩
  have cap : sqNN k*sqNN η+sqNN r=sqNN η := by
    apply NNReal.eq
    change k^2*η^2+r^2=η^2
    rw [k2]; field_simp
  simpa only [cap] using contracted_proxy hr sg k

end
end GameUniqueness.EquilibriumCertificates.UniformSmoothing
