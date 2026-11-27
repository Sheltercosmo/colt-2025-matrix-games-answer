import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Tactic

/-!
# Gaussian evidence along a recorded channel

A sequence of unit-variance observations with known offsets contributes a shift likelihood
depending only on the number and sum of the centered observations. Integrating this
likelihood against a centered Gaussian prior gives both its evidence and the posterior.
These are the single-channel identities in the adaptive Gaussian mixture argument.
-/
namespace MatrixGames.EquilibriumCertificates

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

noncomputable section

/-- A single observation from a translated unit normal compared with the centered model. -/
theorem unitGaussian_density_ratio (x θ : ℝ) :
    gaussianPDFReal θ 1 x =
      Real.exp (θ * x - θ ^ 2 / 2) * gaussianPDFReal 0 1 x := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The likelihood on a recorded channel factors through its count and centered sum. -/
theorem gaussianChannel_likelihood (n : ℕ) (x : Fin n → ℝ) (θ : ℝ) :
    (∏ i, gaussianPDFReal θ 1 (x i)) =
      Real.exp (θ * (∑ i, x i) - (n : ℝ) * θ ^ 2 / 2) *
        ∏ i, gaussianPDFReal 0 1 (x i) := by
  simp_rw [unitGaussian_density_ratio (θ := θ)]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Posterior variance for a centered normal prior after accumulating precision `k`. -/
def channelPosteriorVariance (v : ℝ≥0) (k : ℝ≥0) : ℝ≥0 := v / (1 + k * v)

/-- Integrated likelihood at sufficient statistics `k,z` for a normal prior of variance `v`. -/
def channelEvidence (v k : ℝ≥0) (z : ℝ) : ℝ :=
  (Real.sqrt (1 + (k : ℝ) * v))⁻¹ *
    Real.exp ((v : ℝ) * z ^ 2 / (2 * (1 + (k : ℝ) * v)))

/-- Bayes' density identity for a single observed channel, including precision zero. -/
theorem gaussianChannel_posterior_density (v k : ℝ≥0) (hv : v ≠ 0) (z θ : ℝ) :
    gaussianPDFReal 0 v θ * Real.exp (θ * z - (k : ℝ) * θ ^ 2 / 2) =
      channelEvidence v k z *
        gaussianPDFReal ((channelPosteriorVariance v k : ℝ) * z)
          (channelPosteriorVariance v k) θ := by
  have vpos : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have dpos : 0 < 1 + (k : ℝ) * v := by positivity
  have spos : 0 < Real.sqrt (1 + (k : ℝ) * v) := Real.sqrt_pos.2 dpos
  have e : -(θ ^ 2) / (2 * v) + (θ * z - (k : ℝ) * θ ^ 2 / 2) =
      (v : ℝ) * z ^ 2 / (2 * (1 + (k : ℝ) * v)) +
      -(θ - (v : ℝ) / (1 + (k : ℝ) * v) * z) ^ 2 / (2 * ((v : ℝ) / (1 + (k : ℝ) * v))) := by
    field_simp [ne_of_gt vpos, ne_of_gt dpos]
    ring
  unfold gaussianPDFReal channelPosteriorVariance channelEvidence
  push_cast
  rw [sub_zero]
  have hs : Real.sqrt (2 * Real.pi * ((v : ℝ) / (1 + (k : ℝ) * v))) =
      Real.sqrt (2 * Real.pi * v) / Real.sqrt (1 + (k : ℝ) * v) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    ring
  rw [hs]
  rw [mul_assoc, ← Real.exp_add, e, Real.exp_add]
  field_simp
  ring

/-- The actual Gaussian integral of the channel likelihood equals its closed form. -/
theorem gaussianChannel_integrated_likelihood (v k : ℝ≥0) (hv : v ≠ 0) (z : ℝ) :
    (∫ θ : ℝ, Real.exp (θ * z - (k : ℝ) * θ ^ 2 / 2) ∂gaussianReal 0 v) =
      channelEvidence v k z := by
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  simp_rw [gaussianChannel_posterior_density v k hv z]
  have hpost : channelPosteriorVariance v k ≠ 0 := by
    unfold channelPosteriorVariance
    exact div_ne_zero hv (by positivity)
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hpost, mul_one]

end
end MatrixGames.EquilibriumCertificates
