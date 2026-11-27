import MatrixGames.EquilibriumCertificates.GaussianShiftPrior
import Mathlib.MeasureTheory.Measure.Real

/-! # Posterior mass near a critical row shift

The precision mixture puts a fixed multiple of `1/(h d²)` on the interval
`[3d,4d]`. Tilting the prior by the likelihood of a retained row preserves
an explicit fraction of that mass. -/

namespace MatrixGames.EquilibriumCertificates
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

def shiftIntervalConstant : ℝ :=
  (11 / 800) * (gaussianReal 0 1).real (Ioc (9/10 : ℝ) 1)

theorem shiftIntervalConstant_pos : 0 < shiftIntervalConstant := by
  apply mul_pos (by norm_num : (0:ℝ) < 11/800)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro e
  have h := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero e
  rw [Real.volume_Ioc] at h
  norm_num at h

/-- A quantitative prior small-ball bound, uniform in the slack and the scale. -/
theorem gaussianShiftPrior_interval {d h : ℝ} (hd : 0 < d) (hh : 1 ≤ h*d^2) :
    shiftIntervalConstant / (h*d^2) ≤ (gaussianShiftPrior h).real (Icc (3*d) (4*d)) := by
  have hp : 0 < h := by by_contra! hn; nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg d)]
  let a := 1/(4*d)
  let b := 3/(10*d)
  let U := Ioc (a^2) (b^2)
  let Y := Ioc (9/10 : ℝ) 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have da : d*a = 1/4 := by dsimp [a]; field_simp; ring
  have db : d*b = 3/10 := by dsimp [b]; field_simp; ring
  have ub : b^2 ≤ h := by
    apply (le_of_mul_le_mul_left _ (sq_pos_of_pos hd) : _ ≤ _)
    rw [← mul_pow,db]
    linarith
  have subU : U ⊆ Ioc 0 h := fun u hu => ⟨lt_of_le_of_lt (sq_nonneg _) hu.1,hu.2.trans ub⟩
  have rect : U ×ˢ Y ⊆ drawShift ⁻¹' Icc (3*d) (4*d) := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    have up := (subU hu).1
    have lo := Real.sqrt_le_sqrt hu.1.le
    have hi := Real.sqrt_le_sqrt hu.2
    rw [Real.sqrt_sq ha.le] at lo
    rw [Real.sqrt_sq hb.le] at hi
    have H1 := mul_le_mul_of_nonneg_left hi hd.le
    have H2 := mul_le_mul_of_nonneg_left lo hd.le
    change 9/10 < y ∧ y ≤ 1 at hy
    change 3*d ≤ y / Real.sqrt u ∧ y / Real.sqrt u ≤ 4*d
    constructor
    · apply (le_div_iff₀ (Real.sqrt_pos.mpr up)).mpr; linarith
    · apply (div_le_iff₀ (Real.sqrt_pos.mpr up)).mpr; linarith
  have hrect : ENNReal.ofReal (b^2-a^2) * (gaussianReal 0 1) Y ≤
      slabMass h (Icc (3*d) (4*d)) := by
    rw [slabMass, Measure.map_apply measurable_drawShift measurableSet_Icc]
    refine le_trans ?_ (measure_mono rect)
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr subU,
      Real.volume_Ioc]
  have bound : ENNReal.ofReal (1/(2*h)) * (ENNReal.ofReal (b^2-a^2) * (gaussianReal 0 1) Y)
      ≤ gaussianShiftPrior h (Icc (3*d) (4*d)) := by
    unfold gaussianShiftPrior
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,smul_eq_mul]
    exact (mul_le_mul_left' hrect _).trans (le_add_self)
  haveI := gaussianShiftPrior_probability h hp
  have H := ENNReal.toReal_mono (measure_ne_top _ _) bound
  have idiff : b^2 - a^2 = 11/(400*d^2) := by dsimp [a,b]; field_simp; ring
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, idiff, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at H
  refine le_trans (le_of_eq ?_) H
  unfold shiftIntervalConstant
  change _ = _ * (_ * (gaussianReal 0 1).real (Ioc (9/10:ℝ) 1))
  ring

/-- Bayes' update of one channel after a count and a centered score. -/
def rowPosterior (h : ℝ) (k : ℕ) (z : ℝ) : Measure ℝ :=
  (gaussianShiftPrior h).withDensity fun θ =>
    ENNReal.ofReal (Real.exp (θ*z-(k:ℝ)*θ^2/2) / spikeSlabEvidence h k z)

theorem rowPosterior_probability {h : ℝ} (hh : 0 < h) (k : ℕ) (z : ℝ) (hz : k=0 → z=0) :
    IsProbabilityMeasure (rowPosterior h k z) := by
  have H := gaussianShiftPrior_evidence h hh k z hz
  have hp := spikeSlab_pos h hh k z
  have hi := Integrable.of_integral_ne_zero (H.trans_ne hp.ne')
  constructor
  rw [rowPosterior, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (ae_of_all _ (fun θ => div_nonneg
      (Real.exp_pos _).le hp.le)), integral_div, H, div_self hp.ne', ENNReal.ofReal_one]

/-- Counts, scores, and the observed Bayes factor control the posterior probability
of a shift that invalidates a retained row. -/
theorem rowPosterior_interval {d h L z : ℝ} {k : ℕ} (hd : 0 < d) (hh : 1 ≤ h*d^2)
    (hz : k=0 → z=0) (hL : 0 ≤ L)
    (count : (k:ℝ)*d^2 ≤ L/500) (score : |z| * d ≤ L/500)
    (evidence : spikeSlabEvidence h k z ≤ Real.exp (L/50)) :
    Real.exp (-L/20) * (shiftIntervalConstant / (h*d^2)) ≤
      (rowPosterior h k z).real (Icc (3*d) (4*d)) := by
  have hp : 0 < h := by by_contra! hn; nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg d)]
  haveI := rowPosterior_probability hp k z hz
  haveI := gaussianShiftPrior_probability h hp
  let I := Icc (3*d) (4*d)
  have point (θ : ℝ) (ht : θ ∈ I) : Real.exp (-L/20) ≤
      Real.exp (θ*z-(k:ℝ)*θ^2/2) / spikeSlabEvidence h k z := by
    have hθ := ht.2
    have tpos : 0 ≤ θ := le_trans (by positivity) ht.1
    have t1 : θ*z ≥ -(4*d*|z|) := by
      have e1 := mul_le_mul_of_nonneg_left (neg_abs_le z) tpos
      have e2 := mul_le_mul_of_nonneg_right hθ (abs_nonneg z)
      nlinarith
    have t2 : (k:ℝ)*θ^2 ≤ (k:ℝ)*(4*d)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tpos hθ 2) (by positivity)
    apply (le_div_iff₀ (spikeSlab_pos h hp k z)).mpr
    refine (mul_le_mul_of_nonneg_left evidence (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have b : ENNReal.ofReal (Real.exp (-L/20)) * gaussianShiftPrior h I ≤ rowPosterior h k z I := by
    rw [rowPosterior,withDensity_apply _ measurableSet_Icc]
    calc
      _ = ∫⁻ _ in I, ENNReal.ofReal (Real.exp (-L/20)) ∂gaussianShiftPrior h := by simp [I]
      _ ≤ _ := lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono
        (fun θ ht => ENNReal.ofReal_le_ofReal (point θ ht)))
  have realb := ENNReal.toReal_mono (measure_ne_top _ _) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at realb
  exact (mul_le_mul_of_nonneg_left (gaussianShiftPrior_interval hd hh) (Real.exp_pos _).le).trans realb

end
end MatrixGames.EquilibriumCertificates
