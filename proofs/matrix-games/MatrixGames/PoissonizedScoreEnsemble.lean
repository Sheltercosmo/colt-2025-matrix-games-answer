import MatrixGames.PoissonizedCoreNormalization
import MatrixGames.SupportSizeFromDeletionScores

/-! The Poissonized ensemble of actual support statistics, and its exact
two-parameter exponential change of measure. Dimension zero is excluded
from the game and its omitted probability is kept explicitly. -/
namespace GameUniqueness.PoissonBridge
open Set MeasureTheory ProbabilityTheory ActualSupport Poissonization Selector
open scoped ENNReal NNReal

abbrev State := Mark × ℕ

noncomputable def coreBase (μ : Measure ℝ) : Measure State :=
  Measure.sum fun j : ℕ =>
    ((iid μ (Fin (j+1)) (Fin (j+1))).restrict (markedCore μ univ)).map
      (fun A => (mark μ A,j+1))

noncomputable def density (r s : ℝ≥0) (x : State) : ℝ≥0∞ :=
  markMass r s x.1.1 x.1.2.1 x.2

theorem measurable_density (r s : ℝ≥0) : Measurable (density r s) := by
  apply measurable_from_prod_countable
  intro k
  unfold density markMass markedWeight
  fun_prop

noncomputable def ensemble (μ : Measure ℝ) (r s : ℝ≥0) : Measure State :=
  (coreBase μ).withDensity (density r s)

theorem lintegral_ensemble (μ : Measure ℝ) [IsProbabilityMeasure μ] (r s : ℝ≥0)
    (g : State → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂ensemble μ r s = ∑' k : ℕ, ∫⁻ A in markedCore μ univ,
      density r s (mark μ A,k+1) * g (mark μ A,k+1) ∂iid μ (Fin (k+1)) (Fin (k+1)) := by
  unfold ensemble coreBase
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_density r s) hg,lintegral_sum_measure]
  apply tsum_congr
  intro k
  exact lintegral_map ((measurable_density r s).mul hg) ((mark_measurable μ).prodMk measurable_const)

private theorem positive_sum (r : ℝ≥0) :
    ∑' n : ℕ, poissonPMF r (n+1) = ENNReal.ofReal (1-Real.exp (-(r:ℝ))) := by
  have H := (poissonPMFRealSum r).summable.tsum_eq_zero_add
  rw [(poissonPMFRealSum r).tsum_eq] at H
  simp only [poissonPMFReal,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one] at H
  have h : ∑' n : ℕ, poissonPMFReal r (n+1) = 1-Real.exp (-(r:ℝ)) := by
    change _ = _
    unfold poissonPMFReal
    linarith only [H]
  rw [←h,ENNReal.ofReal_tsum_of_nonneg (fun _ => poissonPMFReal_nonneg)
    ((poissonPMFRealSum r).summable.comp_injective Nat.succ_injective)]
  rfl

theorem ensemble_univ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (r s : ℝ≥0) :
    ensemble μ r s univ = ENNReal.ofReal (1-Real.exp (-(r:ℝ))) * ENNReal.ofReal (1-Real.exp (-(s:ℝ))) := by
  have H := lintegral_ensemble μ r s (fun _ => 1) measurable_const
  simp only [lintegral_const,one_mul,mul_one,Measure.restrict_apply_univ] at H
  rw [H]
  exact (total_mixed_mass μ r s).trans (by rw [positive_sum,positive_sum])

noncomputable def intensity (r : ℝ≥0) (a : ℝ) : ℝ≥0 := ⟨(r:ℝ)*Real.exp a,by positivity⟩

noncomputable def logFactor (r : ℝ≥0) (a : ℝ) (k : ℕ) (f : ℝ≥0) : ℝ :=
  (k:ℝ)*a + ((intensity r a:ℝ)-(r:ℝ))*((f:ℝ)-1)

private theorem one_intensity_change (r f : ℝ≥0) (a : ℝ) (k : ℕ) :
    markedWeight (intensity r a) f k = markedWeight r f k * Real.exp (logFactor r a k f) := by
  unfold markedWeight logFactor
  change ((r:ℝ)*Real.exp a)^k / _ * Real.exp (((r:ℝ)*Real.exp a)*f-(r:ℝ)*Real.exp a) = _
  rw [mul_pow,←Real.exp_nat_mul]
  unfold intensity
  rw [Real.exp_add,show ∀ b c d e : ℝ, b*c*(d*e)=b*(d*(c*e)) by intros; ring,
    ←Real.exp_add,show ∀ b c d : ℝ, b*c/d=b/d*c by intros; ring,mul_assoc]
  congr 2
  congr 1
  change _ = (r:ℝ)*f-r+((r:ℝ)*Real.exp a-r)*((f:ℝ)-1)
  ring

noncomputable def jointLog (r s : ℝ≥0) (a b : ℝ) (z : State) : ℝ :=
  logFactor r a z.2 z.1.1 + logFactor s b z.2 z.1.2.1

theorem measurable_jointLog (r s : ℝ≥0) (a b : ℝ) : Measurable (jointLog r s a b) := by
  unfold jointLog logFactor
  fun_prop

/-- Exact exponential tilt between arbitrary positive or zero intensities. -/
theorem change_intensity (μ : Measure ℝ) (r s : ℝ≥0) (a b : ℝ) :
    (ensemble μ r s).withDensity (fun z => ENNReal.ofReal (Real.exp (jointLog r s a b z))) =
      ensemble μ (intensity r a) (intensity s b) := by
  unfold ensemble
  have hm : Measurable (fun z => ENNReal.ofReal (Real.exp (jointLog r s a b z))) :=
    (Real.measurable_exp.comp (measurable_jointLog ..)).ennreal_ofReal
  rw [←withDensity_mul _ (measurable_density r s) hm]
  congr 1
  funext z
  unfold density markMass jointLog
  simp only [Pi.mul_apply,one_intensity_change,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul (markedWeight_nonneg ..)]
  ac_rfl

/-- Exact moment identity for the actual marked finite-dimensional ensemble.
Its numerator comes directly from the positive probabilities of the two
new Poisson dimensions. -/
theorem exact_laplace (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (r s : ℝ≥0) (a b : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (jointLog r s a b z)) ∂ensemble μ r s =
      ENNReal.ofReal (1-Real.exp (-(intensity r a:ℝ))) * ENNReal.ofReal (1-Real.exp (-(intensity s b:ℝ))) := by
  rw [←ensemble_univ μ,←change_intensity μ r s a b,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (r s : ℝ≥0) : IsFiniteMeasure (ensemble μ r s) :=
  ⟨by rw [ensemble_univ]; finiteness⟩

theorem ensemble_scores (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (r s : ℝ≥0) :
    ∀ᵐ z ∂ensemble μ r s, (z.1.1:ℝ) ≤ 1 ∧ (z.1.2.1:ℝ) ≤ 1 ∧
      min (z.1.1:ℝ) (z.1.2.1:ℝ) ≤ 1/2 ∧ 1/2 ≤ max (z.1.1:ℝ) (z.1.2.1:ℝ) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply Measure.ae_sum_iff.mpr
  intro k
  have hm : Measurable (fun A : Board (Fin (k+1)) (Fin (k+1)) => (mark μ A,k+1)) :=
    (mark_measurable μ).prodMk measurable_const
  have hF : Measurable fun z : State => (z.1.1:ℝ) := measurable_fst.fst.coe_nnreal_real
  have hG : Measurable fun z : State => (z.1.2.1:ℝ) := measurable_fst.snd.fst.coe_nnreal_real
  apply (ae_map_iff hm.aemeasurable ((measurableSet_le hF measurable_const).inter
    ((measurableSet_le hG measurable_const).inter ((measurableSet_le (hF.min hG) measurable_const).inter
      (measurableSet_le measurable_const (hF.max hG)))))).mpr
  apply Filter.Eventually.of_forall
  intro A
  have br := MedianSupport.scores_bracket μ sym A
  refine ⟨F_le_one _ _,G_le_one _ _,?_⟩
  change min ((mark μ A).1:ℝ) ((mark μ A).2.1:ℝ) ≤ 1/2 ∧ 1/2 ≤ max ((mark μ A).1:ℝ) ((mark μ A).2.1:ℝ)
  rcases br with ⟨h,h'⟩|⟨h,h'⟩
  · exact ⟨(min_le_left ..).trans h,h'.trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans h,h'.trans (le_max_left ..)⟩

theorem laplace_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (r s : ℝ≥0) (a b : ℝ) :
    Integrable (fun z => Real.exp (jointLog r s a b z)) (ensemble μ r s) := by
  refine ⟨(Real.measurable_exp.comp (measurable_jointLog ..)).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.exp_pos _).le)).mpr
  rw [exact_laplace]; finiteness

theorem real_laplace (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (r s : ℝ≥0) (a b : ℝ) :
    ∫ z, Real.exp (jointLog r s a b z) ∂ensemble μ r s =
      (1-Real.exp (-(intensity r a:ℝ))) * (1-Real.exp (-(intensity s b:ℝ))) := by
  have H := congrArg ENNReal.toReal (exact_laplace μ r s a b)
  rw [←ofReal_integral_eq_lintegral_ofReal (laplace_integrable ..) (.of_forall fun _ => (Real.exp_pos _).le)] at H
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))))] using H

end GameUniqueness.PoissonBridge
