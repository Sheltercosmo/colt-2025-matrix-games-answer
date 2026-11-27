import MatrixGames.EquilibriumCertificates.InterleavedGaussianEvidence

/-! # Product spike-and-slab prior as an actual probability measure -/
namespace MatrixGames.EquilibriumCertificates
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
noncomputable section

def drawShift (pair : ℝ × ℝ) : ℝ := pair.2 / Real.sqrt pair.1
theorem measurable_drawShift : Measurable drawShift :=
  measurable_snd.div (Real.continuous_sqrt.measurable.comp measurable_fst)

def slabMass (h : ℝ) : Measure ℝ :=
  Measure.map drawShift ((volume.restrict (Ioc 0 h)).prod (gaussianReal 0 1))

/-- Half the prior is an atom at the null shift. In its continuous component,
`u` is uniform on `(0,h)` and the channel shift conditionally has law `N(0,1/u)`. -/
def gaussianShiftPrior (h : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/2) • Measure.dirac 0 + ENNReal.ofReal (1/(2*h)) • slabMass h

theorem gaussianShiftPrior_probability (h : ℝ) (hh : 0 < h) :
    IsProbabilityMeasure (gaussianShiftPrior h) := by
  have mass : slabMass h univ = ENNReal.ofReal h := by
    simp [slabMass, Measure.map_apply measurable_drawShift MeasurableSet.univ,
      Real.volume_Ioc]
    rw [← univ_prod_univ, Measure.prod_prod]
    simp [Real.volume_Ioc]
  constructor
  simp only [gaussianShiftPrior, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ (0:ℝ)), smul_eq_mul, mul_one, mass]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  convert ENNReal.ofReal_one using 2
  field_simp
  ring

private def fixedShiftLR (k z x : ℝ) := Real.exp (x*z-k*x^2/2)
private theorem fixedShiftLR_measurable (k z : ℝ) : Measurable (fixedShiftLR k z) := by
  unfold fixedShiftLR
  fun_prop

private theorem fixedShiftLR_integrable (k z : ℝ) (hk : 0 < k) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fixedShiftLR k z) μ := by
  apply (integrable_const (μ := μ) (Real.exp (z^2/(2*k)))).mono'
      (fixedShiftLR_measurable k z).aestronglyMeasurable
  apply ae_of_all
  intro x
  unfold fixedShiftLR
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (k*x-z)]

theorem gaussianShiftPrior_evidence (h : ℝ) (hh : 0 < h) (k : ℕ) (z : ℝ) (hz : k=0 → z=0) :
    (∫ θ : ℝ, Real.exp (θ*z - (k:ℝ)*θ^2/2) ∂gaussianShiftPrior h) =
      spikeSlabEvidence h k z := by
  haveI := gaussianShiftPrior_probability h hh
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hz rfl,spikeSlabEvidence]
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  let L := fixedShiftLR k z
  have lm : Measurable L := fixedShiftLR_measurable _ _
  haveI : IsFiniteMeasure (slabMass h) :=
    inferInstanceAs (IsFiniteMeasure (Measure.map drawShift
      ((volume.restrict (Ioc 0 h)).prod (gaussianReal 0 1))))
  have si : Integrable L (slabMass h) := fixedShiftLR_integrable _ _ kp _
  have sla : (∫ θ, L θ ∂slabMass h) = ∫ u in (0)..h, precisionEvidence k z u := by
    unfold slabMass
    rw [integral_map measurable_drawShift.aemeasurable lm.aestronglyMeasurable]
    have ii : Integrable (fun p : ℝ × ℝ => L (drawShift p))
        ((volume.restrict (Ioc 0 h)).prod (gaussianReal 0 1)) :=
      (integrable_map_measure lm.aestronglyMeasurable measurable_drawShift.aemeasurable).mp si
    rw [integral_prod _ ii,intervalIntegral.integral_of_le hh.le]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro u hu
    have up := hu.1
    let v : ℝ≥0 := ⟨u,up.le⟩
    have hv : v ≠ 0 := by
      intro e
      exact up.ne' (congrArg NNReal.toReal e)
    have maplaw : (gaussianReal 0 1).map (fun x => (Real.sqrt u)⁻¹*x) =
        gaussianReal 0 v⁻¹ := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · apply NNReal.eq
        simp [v,inv_pow,Real.sq_sqrt up.le]
    have E := precisionEvidence_integral v (k:ℝ≥0) hv z
    simp only [NNReal.coe_natCast] at E
    change (∫ y : ℝ, L (drawShift (u,y)) ∂gaussianReal 0 1) = precisionEvidence (k:ℝ) z (v:ℝ)
    rw [E, ← maplaw]
    change _ = ∫ y : ℝ, L y ∂ _
    rw [integral_map (by fun_prop) lm.aestronglyMeasurable]
    congr 1
    funext x
    change L (x / Real.sqrt u) = L ((Real.sqrt u)⁻¹*x)
    rw [div_eq_inv_mul]
  change (∫ θ, L θ ∂gaussianShiftPrior h) = _
  unfold gaussianShiftPrior
  have a : Integrable L (ENNReal.ofReal (1/2) • Measure.dirac 0) :=
    (fixedShiftLR_integrable _ _ kp _).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure a (si.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,integral_dirac, sla]
  simp only [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/2:ℝ)), ENNReal.toReal_ofReal (by positivity :
    0 ≤ 1/(2*h)), smul_eq_mul]
  simp [L,fixedShiftLR,spikeSlabEvidence,hk.ne']
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem no_data_zero_sum (xs : List (ι × ℝ)) (i : ι) :
    recordCount xs i = 0 → recordSum xs i = 0 := by
  induction xs with
  | nil => simp [recordSum]
  | cons hd xs ih =>
    obtain ⟨j,x⟩ := hd
    by_cases e : i = j
    · subst i
      simp [recordCount]
    · simpa [recordCount,recordSum,Function.update_of_ne e] using ih

/-- Integrating the full realized-path likelihood against the actual independent
spike-and-slab shift prior gives the product of explicit channel evidences. -/
theorem spikeSlab_recordLikelihood (h : ℝ) (hh : 0 < h) (xs : List (ι × ℝ)) :
    (∫ θ, recordLikelihood θ xs ∂Measure.pi (fun _ : ι => gaussianShiftPrior h)) =
      ∏ i, spikeSlabEvidence h (recordCount xs i) (recordSum xs i) := by
  haveI := gaussianShiftPrior_probability h hh
  rw [integrated_recordLikelihood]
  apply Finset.prod_congr rfl
  intro i _
  exact gaussianShiftPrior_evidence h hh _ _ (no_data_zero_sum xs i)

/-- Product of the observation densities along an action and observation record,
with an arbitrary vector of fixed mean shifts. -/
def recordDensity (shift : ι → ℝ) : List (ι × ℝ) → ℝ
  | [] => 1
  | (i,x)::xs => gaussianPDFReal (shift i) 1 x * recordDensity shift xs

omit [Fintype ι] [DecidableEq ι] in
theorem recordDensity_ratio (shift : ι → ℝ) (xs : List (ι × ℝ)) :
    recordDensity shift xs = recordLikelihood shift xs * recordDensity (fun _ => 0) xs := by
  induction xs with
  | nil => simp [recordDensity,recordLikelihood]
  | cons hd xs ih =>
    obtain ⟨i,x⟩ := hd
    simp only [recordDensity,recordLikelihood]
    rw [unitGaussian_density_ratio x (shift i),ih]
    ring

/-- Full observed path density after mixing the unknown channel means. -/
theorem spikeSlab_recordDensity (h : ℝ) (hh : 0 < h) (xs : List (ι × ℝ)) :
    (∫ θ, recordDensity θ xs ∂Measure.pi (fun _ : ι => gaussianShiftPrior h)) =
      (∏ i, spikeSlabEvidence h (recordCount xs i) (recordSum xs i)) *
        recordDensity (fun _ => 0) xs := by
  conv_lhs => enter [2,θ]; rw [recordDensity_ratio θ xs]
  rw [integral_mul_const,spikeSlab_recordLikelihood h hh]
end
end MatrixGames.EquilibriumCertificates
