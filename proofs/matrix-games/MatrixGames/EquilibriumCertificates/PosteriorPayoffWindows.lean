import MatrixGames.EquilibriumCertificates.GaussianBoardPosterior
import MatrixGames.EquilibriumCertificates.HiddenRowPayoffChannels

/-! # Simultaneous normal posterior windows relative to a common intercept -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LatentSearch
open Real MeasureTheory ProbabilityTheory Set MatrixGames.EquilibriumCertificates
open scoped ENNReal NNReal BigOperators
noncomputable section

def window (a b w : ℝ) := {z : Fin 3→ℝ | |z 0-z 2-a|≤w ∧ |z 1-z 2-b|≤w}

theorem window_measurable (a b w : ℝ) : MeasurableSet (window a b w) := by
  rw [window,Set.setOf_and]; apply MeasurableSet.inter <;> exact measurableSet_le (by fun_prop) measurable_const

private theorem interval_bound (m x w : ℝ) (v : ℝ≥0) (vp : v≠0) (hw : 0≤w) :
    gaussianReal m v (Icc (x-w) (x+w)) ≤ ENNReal.ofReal (2*w*sqrt ((v:ℝ)⁻¹)) := by
  have density (y : ℝ) : gaussianPDF m v y ≤ ENNReal.ofReal (sqrt ((v:ℝ)⁻¹)) := by
    unfold gaussianPDF
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    have expb : exp (-(y-m)^2/(2*v))≤1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    refine (mul_le_of_le_one_right (by positivity) expb).trans ?_
    rw [sqrt_inv]
    apply (inv_le_inv₀ (by positivity : 0<sqrt (2*π*v)) (by positivity : 0<sqrt (v:ℝ))).mpr
    apply sqrt_le_sqrt
    exact (le_mul_of_one_le_left v.coe_nonneg (by linarith [Real.two_le_pi] : 1≤2*π))
  rw [gaussianReal_apply _ vp _]
  refine (setLIntegral_mono' measurableSet_Icc (fun y _ => density y)).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Icc]
  rw [show x+w-(x-w)=2*w by ring,ENNReal.ofReal_mul (by positivity : 0≤2*w),mul_comm]

theorem product_two_windows (μ : Fin 3→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (a b w : ℝ) (B : ℝ≥0∞)
    (h : ∀ i : Fin 2, ∀ x : ℝ, μ ((2:Fin 3).succAbove i) (Icc (x-w) (x+w)) ≤ B) :
    Measure.pi μ (window a b w) ≤ B^2 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let offs (i : Fin 2) := if i=0 then a else b
  let E := {v : ℝ × (Fin 2→ℝ) | ∀ i, v.2 i ∈ Icc (v.1+offs i-w) (v.1+offs i+w)}
  have me : MeasurableSet E := by
    simp only [E,Set.setOf_forall,Set.mem_Icc,Set.setOf_and]
    exact MeasurableSet.iInter fun i => (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  have sub : window a b w ⊆ e ⁻¹' E := by
    intro z hz
    have u := abs_le.mp hz.1; have v := abs_le.mp hz.2
    intro i; fin_cases i
    · change z 2+a-w≤z 0 ∧ z 0≤z 2+a+w; constructor <;> linarith
    · change z 2+b-w≤z 1 ∧ z 1≤z 2+b+w; constructor <;> linarith
  have mp := measurePreserving_piFinSuccAbove μ (2:Fin 3)
  refine (measure_mono sub).trans ?_
  rw [mp.measure_preimage me.nullMeasurableSet,Measure.prod_apply me]
  have each (x : ℝ) : Measure.pi (fun i => μ ((2:Fin 3).succAbove i)) (Prod.mk x ⁻¹' E) ≤ B^2 := by
    have eq : Prod.mk x ⁻¹' E = Set.pi Set.univ (fun i => Icc (x+offs i-w) (x+offs i+w)) := by
      ext y; simp only [E,Set.mem_preimage,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,forall_true_left]
    rw [eq,Measure.pi_pi,Fin.prod_univ_two,pow_two]
    exact mul_le_mul' (h 0 _) (h 1 _)
  exact (lintegral_mono each).trans_eq (by simp)

theorem count_le_time {I : Type*} [DecidableEq I] (xs : List (I×ℝ)) (i : I) :
    recordCount xs i≤xs.length := by
  induction xs with
  | nil => simp [recordCount]
  | cons x xs ih =>
    rcases x with ⟨j,y⟩
    by_cases eq : i=j
    · subst j; simp [recordCount]; omega
    · simp [recordCount,Function.update_of_ne eq]; omega

theorem posterior_windows (v : ℝ≥0) (hv : 0<v) (xs : List (Fin 3×ℝ)) (a b w : ℝ) (hw : 0≤w) :
    normalRecordPosterior v xs (window a b w) ≤ ENNReal.ofReal ((2*w)^2*((v:ℝ)⁻¹+xs.length)) := by
  let μ i := channelPosterior v (recordCount xs i) (recordSum xs i)
  haveI (i : Fin 3) : IsProbabilityMeasure (μ i) := inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))
  let d := (v:ℝ)⁻¹+xs.length
  have vp : 0<(v:ℝ) := by exact_mod_cast hv
  have nn : 0≤d := by dsimp [d]; positivity
  have h := product_two_windows μ a b w (ENNReal.ofReal (2*w*sqrt d)) (by
    intro i x
    let j := (2:Fin 3).succAbove i
    let k := recordCount xs j
    have varpos : channelPosteriorVariance v k≠0 := div_ne_zero hv.ne' (by positivity)
    apply (interval_bound _ x w _ varpos hw).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sqrt_le_sqrt
    have eq : ((channelPosteriorVariance v k:ℝ)⁻¹)=(v:ℝ)⁻¹+k := by
      simp only [channelPosteriorVariance,NNReal.coe_div,NNReal.coe_add,NNReal.coe_one,NNReal.coe_mul,
        NNReal.coe_natCast]; field_simp
    rw [eq]
    exact add_le_add_left (Nat.cast_le.mpr (count_le_time xs j)) _)
  apply h.trans_eq
  rw [←ENNReal.ofReal_pow (by positivity),mul_pow,Real.sq_sqrt nn]
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LatentSearch

