import MatrixGames.EquilibriumCertificates.GaussianInnovationMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

/-! # Summing posterior interval probabilities across all deviations -/
namespace GameUniqueness.EquilibriumCertificates.PosteriorAggregation

/-- Square-completion in the Gaussian one-step drift. Here D and Q
represent the conditional increments of the weighted square and the
unscaled fourth-order correction, respectively. -/
theorem channel_drift_square (V D Q : ℝ) (hd : -(2*V) ≤ D)
    (hq : Q ≤ -V^2+6*V+3) :
    (V-6)^2 / 3 ≤ D - Q/3 + 13 := by
  nlinarith

/-- The correction has value zero on the empty channel. -/
theorem empty_potential (h : ℝ) :
    MatrixGames.EquilibriumCertificates.channelPotential h 0 0 = 0 := by
  simp [MatrixGames.EquilibriumCertificates.channelPotential]

open MatrixGames.EquilibriumCertificates in
/-- Every transition of the compensated channel, including the initial
transition from the empty tape, has nonnegative conditional drift. -/
theorem compensated_channel_step (h : ℝ) (hh : 0 ≤ h) (k : ℕ) (z : ℝ)
    (start : k = 0 → z = 0) :
    channelPotential h k z + 13 * (k : ℝ) ≤
      ∫ y, channelPotential h ((k:ℝ)+1) y + 13*((k:ℝ)+1) ∂gaussianReal z 1 := by
  have hc : (∫ _y : ℝ, 13*((k:ℝ)+1) ∂gaussianReal z 1) = 13*((k:ℝ)+1) := by simp
  rw [integral_add (integrable_channelPotential _ _ _) (integrable_const _), hc]
  cases k with
  | zero =>
    have hz := start rfl
    subst z
    simpa using (show channelPotential h 0 0 ≤
      (∫ y, channelPotential h 1 y ∂gaussianReal 0 1) + 13 by
        linarith [gaussianChannel_firstStep h])
  | succ k =>
    have positive : 1 ≤ (↑(k+1) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    linarith [gaussianChannel_oneStep h (↑(k+1) : ℝ) z hh positive]

/-- Posterior aggregation without deleting any row. 'a' is the reciprocal
slack and 'ell' the log-likelihood penalty used for that row. Keeping
both as functions makes the result independent of the matrix-game model. -/
theorem aggregated_hit_intensity {ι : Type*} (I : Finset ι)
    (a S N ell : ι → ℝ) (W : ℝ) (hW : 0 < W)
    (mass : ∑ i ∈ I, (a i)^2 = W)
    (budget : ∀ i ∈ I, a i ^ 2 * ell i ≤ 4 * a i * |S i| + 8 * N i) :
    W * exp (-((4 * Real.sqrt W * Real.sqrt (∑ i ∈ I, (S i)^2) +
              8 * (∑ i ∈ I, N i)) / W))
      ≤ ∑ i ∈ I, a i ^ 2 * exp (-ell i) := by
  have weights : ∑ i ∈ I, (a i)^2 / W = 1 := by
    rw [← Finset.sum_div, mass, div_self hW.ne']
  have j := convexOn_exp.map_sum_le (t := I)
    (w := fun i => (a i)^2 / W) (p := fun i => -(ell i))
    (fun i hi => div_nonneg (sq_nonneg _) hW.le) weights
    (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at j
  have cs := Real.sum_mul_le_sqrt_mul_sqrt I a (fun i => |S i|)
  simp only [sq_abs, mass] at cs
  have score : ∑ i ∈ I, (a i)^2 * ell i ≤
      4 * Real.sqrt W * Real.sqrt (∑ i ∈ I, (S i)^2) + 8 * (∑ i ∈ I, N i) := by
    apply (Finset.sum_le_sum budget).trans
    rw [Finset.sum_add_distrib]
    simp_rw [mul_assoc (4:ℝ)]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have e1 : (∑ i ∈ I, (a i)^2 / W * -ell i) =
      -((∑ i ∈ I, (a i)^2 * ell i) / W) := by
    simp_rw [show ∀ i, (a i)^2 / W * -ell i =
      -(((a i)^2 * ell i)/W) by intro i; ring]
    rw [Finset.sum_neg_distrib, Finset.sum_div]
  have e2 : (∑ i ∈ I, (a i)^2 / W * exp (-ell i)) =
      (∑ i ∈ I, (a i)^2 * exp (-ell i))/W := by
    simp_rw [show ∀ i, (a i)^2 / W * exp (-ell i) =
      ((a i)^2 * exp (-ell i))/W by intro i; ring]
    rw [Finset.sum_div]
  rw [e1, e2] at j
  have bound := (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right score hW.le))).trans j
  simpa [mul_comm] using (le_div_iff₀ hW).mp bound

/-- The row interval bounds imply the paper's displayed intensity estimate.
Here 'u' is the common nonnegative multiplier c exp(-βL) / h. -/
theorem interval_posterior_aggregation {ι : Type*} (I : Finset ι)
    (d S N ρ : ι → ℝ) (u W : ℝ) (hu : 0 ≤ u) (hW : 0 < W)
    (positive : ∀ i ∈ I, 0 < d i)
    (mass : ∑ i ∈ I, ((d i)⁻¹)^2 = W)
    (hit : ∀ i ∈ I, u * (((d i)⁻¹)^2 *
      exp (-(4 * d i * |S i| + 8 * (d i)^2 * N i))) ≤ ρ i) :
    u * W * exp (-(4 * Real.sqrt ((∑ i ∈ I, (S i)^2)/W) +
                 8 * (∑ i ∈ I, N i)/W)) ≤ ∑ i ∈ I, ρ i := by
  let p i := 4 * d i * |S i| + 8 * d i ^ 2 * N i
  have cost (i) (hi : i ∈ I) : ((d i)⁻¹)^2 * p i ≤
      4 * (d i)⁻¹ * |S i| + 8 * N i := by
    unfold p
    apply le_of_eq
    field_simp [(positive i hi).ne']
    ring
  have j := aggregated_hit_intensity I (fun i => (d i)⁻¹) S N p W hW mass cost
  have massS : 0 ≤ ∑ i ∈ I, S i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ident :
      (4 * √W * √(∑ i ∈ I, S i ^ 2) + 8 * (∑ i ∈ I, N i)) / W =
      4 * √((∑ i ∈ I, S i ^ 2)/W) + 8 * (∑ i ∈ I, N i)/W := by
    rw [Real.sqrt_div massS]
    field_simp [hW.ne', (Real.sqrt_pos.2 hW).ne']
    linear_combination (4 * √(∑ i ∈ I, S i ^ 2) * W) * Real.sq_sqrt hW.le
  rw [ident] at j
  have hj := mul_le_mul_of_nonneg_left j hu
  rw [← mul_assoc] at hj
  apply hj.trans
  calc
    _ = ∑ i ∈ I, u * (((d i)⁻¹)^2 * exp (-p i)) := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum hit

end GameUniqueness.EquilibriumCertificates.PosteriorAggregation
