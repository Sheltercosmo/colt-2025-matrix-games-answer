import MatrixGames.SmoothedValueTailsAndShape
import MatrixGames.TriangularFixedBoardScoreCLT
import MatrixGames.FiniteVarianceValueTails

/-! Value fluctuations on boards of any atomic content via a bounded continuous
perturbation of radius N⁻² and a dimension-uniform inversion of the score. -/
namespace GameUniqueness.AtomicValueCLT
open MeasureTheory ProbabilityTheory Real Filter Set ActualSupport ActualDeletion Selector PoissonBridge
  ScoreInversion ValueFromShape BoundedSmoothing FeasibleShape
open scoped Topology ENNReal NNReal

theorem diff_cdf (μ : ℕ → Measure ℝ) [∀n,IsProbabilityMeasure (μ n)]
    (scores : Tendsto (fun n : ℕ => boardScoreLaw (μ n) (n+1)) atTop
      (𝓝 (⟨gaussianPair (1/4),inferInstance⟩ : ProbabilityMeasure (ℝ×ℝ)))) (x : ℝ) :
    Tendsto (fun n : ℕ => (law (μ n) (n+1) (n+1)).real {z | diffScore (μ n) z ≤ x})
      atTop (𝓝 ((gaussianReal 0 (1/2)).real (Iic x))) := by
  let f : ℝ×ℝ → ℝ := fun z => z.1-z.2
  have cf : Continuous f := continuous_fst.sub continuous_snd
  have L := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ scores cf
  have bd : gaussianReal 0 (1/2) (frontier (Iic x)) = 0 := by
    rw [frontier_Iic]
    exact gaussianReal_absolutelyContinuous _ (by norm_num) (measure_singleton x)
  let Q : ProbabilityMeasure (ℝ×ℝ) := ⟨gaussianPair (1/4),inferInstance⟩
  have eqn : ((ProbabilityMeasure.map Q cf.measurable.aemeasurable) : Measure ℝ) =
      gaussianReal 0 (1/2) := gaussian_difference
  rw [←eqn] at bd
  have limit := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' L bd
  have cv := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp limit
  rw [←eqn]
  apply cv.congr' (.of_forall fun n => ?_)
  have mm : Measurable (fun z : Flat (n+1) (n+1) => stateScores (n+1) (boardState (μ n) z)) :=
    (measurable_stateScores (n+1)).comp (measurable_boardState (μ n) (n+1))
  change ((Measure.map f (Measure.map (fun z => stateScores (n+1) (boardState (μ n) z))
    (law (μ n) (n+1) (n+1)))) (Iic x)).toReal = _
  rw [Measure.map_map cf.measurable mm,Measure.map_apply (cf.measurable.comp mm) measurableSet_Iic]
  rfl

theorem smooth_cdf_for (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0<∫ x : ℝ,x^2 ∂μ) (geom : exclusion μ) (y : ℝ) :
    Tendsto (fun n : ℕ => (law (smooth μ (A.amplitude (n+1))) (n+1) (n+1)).real {z | scaledValue z≤y}) atTop
      (𝓝 ((gaussianReal 0 ⟨π^2*(∫ x : ℝ,x^2 ∂μ)/4,by positivity⟩).real (Iic y))) := by
  let ν (n : ℕ) := smooth μ (A.amplitude (n+1))
  letI : ∀ n, IsProbabilityMeasure (ν n) := fun n => inferInstanceAs (IsProbabilityMeasure (smooth μ _))
  letI : ∀ n, NoAtoms (ν n) := fun n => noAtoms μ (A.pos (Nat.succ_pos n)).ne'
  have sym' n := symmetric μ sym (A.amplitude (n+1))
  have scores := triangular_fixed_clt ν sym'
  let k := JointGameLimit.slope ⟨_,hV.le⟩
  let m := 2*k*y
  rw [←gaussian_rescale _ y hV,show 2*(y/sqrt π)*gaussianPDFReal 0 ⟨_,hV.le⟩ 0=m by
    dsimp [m,k,JointGameLimit.slope]; ring]
  letI : NoAtoms (gaussianReal 0 (1/2)) :=
    ⟨fun x => gaussianReal_absolutelyContinuous _ (by norm_num) (measure_singleton x)⟩
  apply invert_level (fun n => law (ν n) (n+1) (n+1)) (fun _ => scaledValue) (fun n => diffScore (ν n))
    (fun n z => threshold (ν n) z y) y m _ (continuous_cdf _).continuousAt _ _ (diff_cdf ν scores) _
  · intro n z hz
    change diffScore (ν n) z ≤ threshold (ν n) z y
    rw [diff_eq_threshold _ (Nat.succ_pos n)]; exact threshold_mono _ z hz
  · intro n z hz
    change threshold (ν n) z y ≤ diffScore (ν n) z
    rw [diff_eq_threshold _ (Nat.succ_pos n)]; exact threshold_mono _ z hz.le
  · intro δ hδ
    obtain ⟨η,hη,H⟩ := BoundedSmoothing.compact_pass_for A μ sym h₂ hV |y| (δ/2) (half_pos hδ)
    apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _
      (SmoothedValueShape.triangular_shape_for A μ sym h₂ hV geom η hη)
    filter_upwards [H] with n good
    apply measureReal_mono (h₂ := measure_ne_top _ _)
    rintro z hb ⟨cq,cp⟩
    have opt := optimal (readBoard z)
    have hq := good _ opt.2.1 cq y ⟨neg_abs_le _,le_abs_self _⟩
    have hp := good _ opt.1.1 cp (-y) ⟨neg_le_neg (le_abs_self _),neg_le_abs _⟩
    change δ ≤ |threshold (ν n) z y-m| at hb
    rw [threshold_eq _ (sym' n)] at hb
    change |centeredPass (ν n) (q (readBoard z)) y-k*y| < δ/2 at hq
    change |centeredPass (ν n) (p (readBoard z)) (-y)-k*(-y)| < δ/2 at hp
    rw [abs_lt] at hq
    rw [abs_lt,mul_neg] at hp
    apply (not_lt_of_ge hb)
    dsimp only [m]
    rw [abs_lt]
    constructor <;> linarith only [hq.1,hq.2,hp.1,hp.2]

private theorem smooth_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0<∫ x : ℝ,x^2 ∂μ) (geom : exclusion μ) (y : ℝ) :
    Tendsto (fun n : ℕ => (law (smooth μ (radius (n+1))) (n+1) (n+1)).real {z | scaledValue z≤y}) atTop
      (𝓝 ((gaussianReal 0 ⟨π^2*(∫ x : ℝ,x^2 ∂μ)/4,by positivity⟩).real (Iic y))) :=
  smooth_cdf_for inverseSquare μ sym h₂ hV geom y

theorem raw_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hV : 0<∫ x : ℝ,x^2 ∂μ) (geom : exclusion μ) (y : ℝ) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z | scaledValue z≤y}) atTop
      (𝓝 ((gaussianReal 0 ⟨π^2*(∫ x : ℝ,x^2 ∂μ)/4,by positivity⟩).real (Iic y))) := by
  let v : ℝ≥0 := ⟨π^2*(∫ x : ℝ,x^2 ∂μ)/4,by positivity⟩
  have vp : 0<(v:ℝ) := by dsimp [v]; positivity
  let Q := gaussianReal 0 v
  letI : NoAtoms Q := ⟨fun x => gaussianReal_absolutelyContinuous _ (by
    intro hv; exact vp.ne' (congrArg NNReal.toReal hv)) (measure_singleton x)⟩
  let G (x : ℝ) := Q.real (Iic x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,c⟩ := Metric.continuousAt_iff.mp (continuous_cdf Q).continuousAt (ε/2) (half_pos hε)
  let s := d/2
  have hs := half_pos hd
  have low := c (x := y-s) (by rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hs]; exact half_lt_self hd)
  have high := c (x := y+s) (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hs]; exact half_lt_self hd)
  filter_upwards [radius_small.eventually_le_const hs,
    Metric.tendsto_nhds.mp (smooth_cdf μ sym h₂ hV geom (y-s)) (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp (smooth_cdf μ sym h₂ hV geom (y+s)) (ε/2) (half_pos hε)] with n small hl hr
  let N := n+1
  let I := Fin N × Fin N
  let P := source μ I
  let ν := smooth μ (radius N)
  haveI : IsProbabilityMeasure P := ⟨by simp [P,source,Measure.pi_univ]⟩
  let E (x : ℝ) := {z : Flat N N | scaledValue z≤x}
  have meas (x : ℝ) : MeasurableSet (E x) := measurableSet_le
    (measurable_const.mul (measurable_v.comp (by unfold readBoard; fun_prop))) measurable_const
  have l : perturbed (radius N) ⁻¹' E (y-s) ⊆ original ⁻¹' E y := by
    intro z hz
    have h := (abs_le.mp ((value_error (Nat.succ_pos n) (radius_pos (Nat.succ_pos n)).le z).trans small)).1
    change scaledValue (perturbed (radius N) z) ≤ y-s at hz
    change -s≤scaledValue (perturbed (radius N) z)-scaledValue (original z) at h
    exact show scaledValue (original z)≤y by linarith only [h,hz]
  have r : original ⁻¹' E y ⊆ perturbed (radius N) ⁻¹' E (y+s) := by
    intro z hz
    have h := (abs_le.mp ((value_error (Nat.succ_pos n) (radius_pos (Nat.succ_pos n)).le z).trans small)).2
    change scaledValue (original z)≤y at hz
    change scaledValue (perturbed (radius N) z)-scaledValue (original z)≤s at h
    exact show scaledValue (perturbed (radius N) z)≤y+s by linarith only [h,hz]
  have l' := measureReal_mono (μ := P) l
  have r' := measureReal_mono (μ := P) r
  dsimp only [P,Measure.real] at l' r'
  rw [(perturbed_pres μ I _).measure_preimage (meas _).nullMeasurableSet,
    (original_pres μ I).measure_preimage (meas _).nullMeasurableSet] at l'
  rw [(original_pres μ I).measure_preimage (meas _).nullMeasurableSet,
    (perturbed_pres μ I _).measure_preimage (meas _).nullMeasurableSet] at r'
  change (law ν N N).real (E (y-s)) ≤ (law μ N N).real (E y) at l'
  change (law μ N N).real (E y) ≤ (law ν N N).real (E (y+s)) at r'
  change dist ((law ν N N).real (E (y-s))) (G (y-s))<ε/2 at hl
  change dist ((law ν N N).real (E (y+s))) (G (y+s))<ε/2 at hr
  change dist (G (y-s)) (G y)<ε/2 at low
  change dist (G (y+s)) (G y)<ε/2 at high
  change dist ((law μ N N).real (E y)) (G y)<ε
  simp only [Real.dist_eq,abs_lt] at hl hr low high ⊢
  constructor <;> linarith only [hl.1,hr.2,low.1,high.2,l',r']

theorem weak (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (unit : (∫ x : ℝ,x^2 ∂μ)=1) (geom : exclusion μ) :
    Tendsto (valueLaw μ 0 1) atTop (𝓝 targetValueLaw) := by
  apply weak_of_cdf
  intro y
  have hv : 0<∫ x : ℝ,x^2 ∂μ := by rw [unit]; norm_num
  have H := raw_cdf μ sym h₂ hv geom y
  simp_rw [flat_scaled_cdf]
  convert H using 3
  change (gaussianReal 0 1).map (fun x : ℝ => Real.pi/2*x) = _
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  apply NNReal.coe_injective
  change (Real.pi/2)^2=Real.pi^2*(∫ x : ℝ, x^2 ∂μ)/4
  rw [unit]
  ring

theorem weak_standard (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2)
    (geom : exclusion μ) : Tendsto (valueLaw μ 0 σ) atTop (𝓝 targetValueLaw) := by
  have hv : 0<∫ x : ℝ,x^2 ∂μ := var ▸ sq_pos_of_pos hσ
  let v : ℝ≥0 := ⟨π^2*(∫ x : ℝ,x^2 ∂μ)/4,by positivity⟩
  have g : (gaussianReal 0 1).map (fun x : ℝ => (σ*(π/2))*x)=gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    apply NNReal.coe_injective
    change (σ*(π/2))^2=π^2*(∫ x : ℝ,x^2 ∂μ)/4
    rw [var]; ring
  apply weak_of_cdf
  intro y
  have tidy (n : ℕ) : (valueLaw μ 0 σ n : Measure ℝ).real (Iic y)=
      (valueLaw μ 0 1 n : Measure ℝ).real (Iic (σ*y)) := by
    simp only [valueLaw,ProbabilityMeasure.toMeasure_map,Measure.real,sub_zero,div_one,
      Measure.map_apply ((measurable_const.mul (measurable_boardValue (Nat.succ_pos n))).div_const σ) measurableSet_Iic,
      Measure.map_apply (measurable_const.mul (measurable_boardValue _)) measurableSet_Iic]
    congr 2
    ext b
    change ((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b/σ ≤ y ↔ _ ≤ σ*y
    rw [div_le_iff₀ hσ,mul_comm σ y]
  have tg : (gaussianReal 0 v).real (Iic (σ*y))=(targetValueLaw : Measure ℝ).real (Iic y) := by
    rw [←g]
    simp only [targetValueLaw,stdGaussian,ProbabilityMeasure.toMeasure_map,Measure.real,
      Measure.map_apply (measurable_const_mul _) measurableSet_Iic]
    congr 2
    ext x
    change (σ*(π/2))*x≤σ*y ↔ (π/2)*x≤y
    rw [mul_assoc,mul_le_mul_iff_of_pos_left hσ]
  simp_rw [tidy,flat_scaled_cdf]
  rw [←tg]
  exact raw_cdf μ sym h₂ hv geom (σ*y)

/-- All fixed positive moments, standard deviation and weak convergence for actual
game values, also for purely atomic entry laws. -/
theorem value_limits (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2)
    (geom : exclusion μ) :
    Tendsto (valueLaw μ 0 σ) atTop (𝓝 targetValueLaw) ∧
    (∀ s : ℝ, 0<s → Tendsto (fun n : ℕ =>
      ∫ b, |((n+1:ℕ):ℝ)*boardValue (Nat.succ_pos n) b/σ|^s ∂iidColumns μ (n+1)) atTop
      (𝓝 ((π/2)^s*∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ)))) ∧
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*sqrt (variance (boardValue (Nat.succ_pos n)) (iidColumns μ (n+1)))/σ)
      atTop (𝓝 (π/2)) := by
  have W := weak_standard μ sym h₂ σ hσ var geom
  exact ⟨W,GeneralValueTails.moments_sd μ sym h₂ σ hσ var geom W⟩

end GameUniqueness.AtomicValueCLT
