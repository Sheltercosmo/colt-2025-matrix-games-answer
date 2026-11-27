import MatrixGames.GameFluctuations
import MatrixGames.GordonGaussianInequality
import MatrixGames.AuxiliaryRowLaw

namespace GameUniqueness.PayoffLaws
open MeasureTheory ProbabilityTheory Real Set GaussianCopy
open scoped NNReal ENNReal
theorem atomMass_zero (μ : Measure ℝ) [NoAtoms μ] : AtomicBridge.atomMass μ=0 := by
  simp [AtomicBridge.atomMass,AtomicBridge.atomSet]

theorem gaussian_proxy : HasSubgaussianMGF id 1 γ := by
  have m (t : ℝ) : mgf id γ t=exp (t^2/2) := by
    simpa using (mgf_gaussianReal (μ:=0) (v:=1) (X:=id) (Measure.map_id (μ:=γ)) t)
  exact ⟨fun t => Integrable.of_integral_ne_zero ((m t).trans_ne (exp_ne_zero _)),
    fun t => by simpa using (m t).le⟩

theorem mean_zero (μ : Measure ℝ) (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) :
    ∫ x : ℝ, x ∂μ=0 := by
  have h := integral_map (μ:=μ) (f:=id) sym.measurable.aemeasurable measurable_id.aestronglyMeasurable
  rw [sym.map_eq] at h
  change (∫ x : ℝ, x ∂μ)=∫ x : ℝ, -x ∂μ at h
  rw [integral_neg] at h; linarith

/-- A common subgaussian proxy follows from bounded support and symmetry
without any density smoothness assumptions. -/
theorem bounded_proxy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (B : ℝ≥0) (hB : 0<B)
    (bounded : ∀ᵐ x : ℝ ∂μ, |x|≤(B:ℝ)) : HasSubgaussianMGF id (B^2) μ := by
  let f := fun x : ℝ => max (-(B:ℝ)) (min (B:ℝ) x)
  have hm : Measurable f := measurable_const.max (measurable_const.min measurable_id)
  have hb (x) : |f x|≤B := abs_le.mpr ⟨le_max_left ..,max_le
    ((neg_nonpos.mpr B.coe_nonneg).trans B.coe_nonneg) (min_le_left ..)⟩
  have eqn : f =ᵐ[μ] id := by
    filter_upwards [bounded] with x hx
    obtain ⟨l,r⟩ := abs_le.mp hx
    exact (show max (-(B:ℝ)) (min B x)=x by rw [min_eq_right r,max_eq_right l])
  have hz := (integral_congr_ae eqn).trans (mean_zero μ sym)
  apply HasSubgaussianMGF.congr (X:=f) _ eqn
  constructor
  · intro t
    refine (integrable_const (exp (|t| * (B:ℝ)))).mono' (measurable_const.mul hm).exp.aestronglyMeasurable ?_
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))
  · intro t
    have H := BoundedDifferences.bounded_centered_mgf μ f hm (show 0<(B:ℝ) from hB) hb hz t
    simpa only [mgf,NNReal.coe_pow,mul_pow] using H

/-- Independent Gaussian regularization adds the two variance proxies. -/
theorem smoothed_proxy (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ≥0}
    (sg : HasSubgaussianMGF id b μ) (η : ℝ) :
    HasSubgaussianMGF id (b+⟨η^2,sq_nonneg _⟩) (SmoothedTightWitness.smoothed μ η) := by
  let ν := SmoothedTightWitness.smoothed μ η
  let f := fun z : ℝ×ℝ => z.1+η*z.2
  have mf : Measurable f := measurable_fst.add (measurable_const.mul measurable_snd)
  have pr : MeasurePreserving f (μ.prod γ) ν := ⟨mf,rfl⟩
  have eqn (t : ℝ) (z : ℝ×ℝ) :
      exp (t*f z)=exp (t*z.1)*exp ((t*η)*z.2) := by rw [←exp_add]; congr 1; dsimp [f]; ring
  constructor
  · intro t
    apply (pr.integrable_comp ((measurable_const.mul measurable_id).exp.aestronglyMeasurable)).mp
    simpa only [Function.comp_def,eqn,id_eq] using (sg.integrable_exp_mul t).mul_prod
      (gaussian_proxy.integrable_exp_mul (t*η))
  · intro t
    have val : mgf id ν t=mgf id μ t*mgf id γ (t*η) := by
      rw [mgf,←pr.map_eq,integral_map (f:=fun x : ℝ => exp (t*id x)) mf.aemeasurable
        (measurable_const.mul measurable_id).exp.aestronglyMeasurable]
      simp only [id_eq,eqn]
      exact integral_prod_mul (fun x : ℝ => exp (t*x)) (fun x : ℝ => exp ((t*η)*x))
    rw [val]
    have hh := mul_le_mul (sg.mgf_le t) (gaussian_proxy.mgf_le (t*η))
      (mgf_nonneg (X:=id) (μ:=γ)) (exp_pos _).le
    apply hh.trans_eq
    rw [←exp_add]; congr 1
    push_cast; ring

theorem third_of_proxy (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ≥0}
    (h : HasSubgaussianMGF id b μ) : Integrable (fun x : ℝ => |x|^3) μ := by
  have es : integrableExpSet id μ=univ := eq_univ_of_forall h.integrable_exp_mul
  exact integrable_pow_abs_of_mem_interior_integrableExpSet (X:=id)
    (show 0∈interior (integrableExpSet id μ) by rw [es]; simp) 3

theorem scale_exclusion (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) (ha : 0<a)
    (ex : FeasibleShape.exclusion μ) : FeasibleShape.exclusion (μ.map (a * ·)) := by
  let ν := μ.map (a * ·)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map (measurable_const_mul a).aemeasurable
  have invp : MeasurePreserving (fun x : ℝ => x/a) ν μ := by
    refine ⟨measurable_id.div_const _,?_⟩
    dsimp [ν]
    rw [Measure.map_map (g:=fun x : ℝ => x/a) (measurable_id.div_const _) (measurable_const_mul _)]
    convert Measure.map_id (μ:=μ) using 2
    ext x; dsimp; field_simp
  intro η hη
  obtain ⟨b,hb,c,hc,C,hC,base⟩ := ex η hη
  refine ⟨a*b,mul_pos ha hb,c,hc,C,hC,?_⟩
  filter_upwards [base] with n hn
  let N := n+1
  let proj := fun (z : ActualDeletion.Flat N N) ij => z ij/a
  have hproj : MeasurePreserving proj (ActualDeletion.law ν N N) (ActualDeletion.law μ N N) :=
    measurePreserving_pi _ _ fun _ => invp
  have sub : FeasibleShape.bad n η (a*b) ⊆ proj ⁻¹' FeasibleShape.bad n η b := by
    rintro z ⟨u,nn,unit,sep,rows⟩
    refine ⟨u,nn,unit,sep,fun i => ?_⟩
    change (∑ j, z (i,j)/a * u j) ≤ b
    simp_rw [div_mul_eq_mul_div,←Finset.sum_div]
    exact (div_le_iff₀ ha).mpr ((rows i).trans_eq (mul_comm ..))
  exact (measureReal_mono (μ:=ActualDeletion.law ν N N) sub).trans
    ((ENNReal.toReal_mono (measure_ne_top _ _) (hproj.measure_preimage_le _)).trans hn)

end GameUniqueness.PayoffLaws
