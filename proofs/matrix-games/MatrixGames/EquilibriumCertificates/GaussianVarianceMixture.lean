import MatrixGames.EquilibriumCertificates.GaussianChannelEvidence
import MatrixGames.EquilibriumCertificates.GaussianInnovationMoments
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! # Gaussian variance mixture at a bounded stopping time

The precision is uniform on `(0,h)`, hence its reciprocal has density
`1/(h v²)` on `[1/h,∞)`. Half of the prior mass is at the zero shift. -/

namespace MatrixGames.EquilibriumCertificates

open Real MeasureTheory ProbabilityTheory Set intervalIntegral
open scoped NNReal ENNReal
noncomputable section

/-- Evidence of the continuous component of the prior at precision `u`. -/
def precisionEvidence (k z u : ℝ) : ℝ :=
  Real.sqrt (u/(u+k)) * Real.exp (z^2/(2*(u+k)))

private def precisionLogEvidence (k z u : ℝ) : ℝ :=
  (Real.log u - Real.log (u+k) + z^2 * (u+k)⁻¹)/2

/-- A mass at the origin and a uniformly chosen precision give a mixture of
closed-form Gaussian channel likelihoods. -/
def spikeSlabEvidence (h : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  if k = 0 then 1 else (1 + (∫ u in (0)..h, precisionEvidence k z u)/h)/2

theorem precisionEvidence_integral (u k : ℝ≥0) (hu : u ≠ 0) (z : ℝ) :
    precisionEvidence k z u =
      ∫ θ : ℝ, Real.exp (θ*z - (k:ℝ)*θ^2/2) ∂gaussianReal 0 (u⁻¹) := by
  rw [gaussianChannel_integrated_likelihood _ _ (inv_ne_zero hu)]
  unfold precisionEvidence channelEvidence
  push_cast
  have up : 0 < (u:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hu)
  have dk : 0 < (u:ℝ)+k := by positivity
  have dt : 0 < 1+(k:ℝ)*(u:ℝ)⁻¹ := by positivity
  congr 1
  · rw [← Real.sqrt_inv]
    congr 1
    field_simp [ne_of_gt up,ne_of_gt dk,ne_of_gt dt]
  · congr 1
    field_simp [ne_of_gt up,ne_of_gt dk,ne_of_gt dt]

private theorem precisionEvidence_as_exp (k z u : ℝ) (hk : 0 < k) (hu : 0 < u) :
    precisionEvidence k z u = Real.exp (precisionLogEvidence k z u) := by
  have dk : 0 < u+k := by positivity
  have ep : 0 < precisionEvidence k z u := by unfold precisionEvidence; positivity
  rw [← Real.exp_log ep]
  congr 1
  unfold precisionEvidence precisionLogEvidence
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_div (ne_of_gt hu) (ne_of_gt dk), Real.log_exp]
  field_simp [dk.ne']
  ring

private theorem precisionIntegrals (h k z : ℝ) (hh : 0 < h) (hk : 0 < k) :
    IntervalIntegrable (precisionLogEvidence k z) volume 0 h ∧
    IntervalIntegrable (precisionEvidence k z) volume 0 h ∧
    (∫ u in (0)..h, precisionLogEvidence k z u) =
      ((z^2-k)*Real.log (1+h/k)-h*Real.log (1+k/h))/2 := by
  have dpos : ∀ x ∈ uIcc 0 h, 0 < x+k := by
    intro x hx
    rw [uIcc_of_le hh.le] at hx
    linarith [hx.1]
  have c1 : ContinuousOn (fun x : ℝ => x+k) (uIcc 0 h) := by fun_prop
  have i1 := (c1.log (fun x hx => (dpos x hx).ne')).intervalIntegrable (μ := volume)
  have i2 := (c1.inv₀ (fun x hx => (dpos x hx).ne')).intervalIntegrable (μ := volume)
  have l0 : IntervalIntegrable Real.log volume 0 h := intervalIntegrable_log'
  refine ⟨((l0.sub i1).add (i2.const_mul _)).div_const 2, ?_, ?_⟩
  · refine ContinuousOn.intervalIntegrable ?_
    unfold precisionEvidence
    apply ContinuousOn.mul
    · exact (continuousOn_id.div c1 fun x hx => (dpos x hx).ne').sqrt
    · apply ContinuousOn.rexp
      exact continuousOn_const.div (continuousOn_const.mul c1)
        (fun x hx => mul_ne_zero (by norm_num) (dpos x hx).ne')
  · unfold precisionLogEvidence
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (l0.sub i1) (i2.const_mul _),
      intervalIntegral.integral_sub l0 i1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right Real.log,
      intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹),
      integral_log_from_zero, integral_log, zero_add, integral_inv_of_pos hk (by positivity)]
    have lhk : Real.log (1+h/k) = Real.log (h+k) - Real.log k := by
      rw [← Real.log_div (by positivity) hk.ne']
      congr 1
      field_simp
      ring
    have lkh : Real.log (1+k/h) = Real.log (h+k) - Real.log h := by
      rw [← Real.log_div (by positivity) hh.ne']
      congr 1
      field_simp
    rw [lhk,lkh,Real.log_div (by positivity) hk.ne']
    ring
private theorem tangent_exp (a b : ℝ) : Real.exp a * (1 + b - a) ≤ Real.exp b := by
  have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [← Real.exp_add] at H
  convert H using 1 <;> ring_nf

/-- Integrated Jensen estimate with the exact logarithmic count weight. -/
theorem spikeSlab_log_lower (h : ℝ) (hh : 0 < h) (n : ℕ) (hn : 0 < n) (z : ℝ) :
    ((z^2-n)*Real.log (1+h/n) - h*Real.log (1+(n:ℝ)/h))/(4*h)
      ≤ Real.log (spikeSlabEvidence h n z) := by
  have kp : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨ig,ie,igval⟩ := precisionIntegrals h n z hh kp
  let a := ((z^2-n)*Real.log (1+h/n) - h*Real.log (1+(n:ℝ)/h))/(4*h)
  have ia : (∫ u in (0)..h, precisionLogEvidence n z u) = 2*h*a := by
    rw [igval]
    unfold a
    field_simp [hh.ne']
    ring
  have it : IntervalIntegrable (fun u => Real.exp a * ((1-a) + precisionLogEvidence n z u))
      volume 0 h := (intervalIntegrable_const.add ig).const_mul _
  have mixbound := intervalIntegral.integral_mono_on_of_le_Ioo hh.le it ie
    (fun u hu => by
      rw [precisionEvidence_as_exp _ _ _ kp hu.1]
      convert tangent_exp a (precisionLogEvidence n z u) using 1
      ring)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const ig,
    intervalIntegral.integral_const, ia, sub_zero, smul_eq_mul] at mixbound
  have atom := tangent_exp a 0
  rw [Real.exp_zero] at atom
  have hfinal : Real.exp a ≤ spikeSlabEvidence h n z := by
    unfold spikeSlabEvidence
    simp only [Nat.ne_of_gt hn, if_false]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    rw [add_comm (1:ℝ)]
    apply (sub_le_iff_le_add).1
    apply (le_div_iff₀ hh).2
    nlinarith [mul_le_mul_of_nonneg_right atom hh.le]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos a).trans_le hfinal)).2 hfinal

theorem spikeSlab_pos (h : ℝ) (hh : 0 < h) (n : ℕ) (z : ℝ) :
    0 < spikeSlabEvidence h n z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spikeSlabEvidence]
  · have nonneg : 0 ≤ ∫ u in (0)..h, precisionEvidence n z u :=
      intervalIntegral.integral_nonneg hh.le (fun x hx => by unfold precisionEvidence; positivity)
    unfold spikeSlabEvidence
    simp only [hn.ne', if_false]
    positivity

theorem charge_le_spikeSlab (h : ℝ) (hh : 0 < h) (n : ℕ) (z : ℝ) :
    stoppedEvidenceCharge h n z ≤ 4*h*Real.log (spikeSlabEvidence h n z) + 14*(n:ℝ) + h := by
  unfold stoppedEvidenceCharge
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [spikeSlabEvidence]
  · have H := (div_le_iff₀ (by positivity : 0 < 4*h)).mp (spikeSlab_log_lower h hh n hn z)
    have x : 0 ≤ (n:ℝ)/h := by positivity
    have hp : 0 < 1+(n:ℝ)/h := by linarith
    have l := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hp) hh.le
    have a : (1+(n:ℝ)/h-1)*h = n := by field_simp
    rw [a] at l
    nlinarith

private theorem payoff_mono (a b : ℕ → ℝ → ℝ≥0∞) (ab : ∀ n z, a n z ≤ b n z)
    (stop : List ℝ → Bool) (fuel n : ℕ) (z : ℝ) (hist : List ℝ) :
    stoppedGaussianPayoff a stop fuel n z hist ≤ stoppedGaussianPayoff b stop fuel n z hist := by
  induction fuel generalizing n z hist with
  | zero => exact ab n z
  | succ fuel ih =>
    simp only [stoppedGaussianPayoff]
    split
    · exact ab n z
    · exact lintegral_mono (fun x => ih (n+1) x (x::hist))

/-- At a bounded adaptive stop the negative log-evidence has expectation at most
`14/(4h)` times the expected number of samples. It is expressed as a single
nonnegative terminal integral with a common offset to avoid subtracting infinities. -/
theorem boundedStopping_spikeSlab_evidence (h : ℝ) (hh : 0 < h)
    (fuel : ℕ) (stop : List ℝ → Bool) :
    ENNReal.ofReal h ≤ stoppedGaussianPayoff (fun n z =>
        ENNReal.ofReal (4*h*Real.log (spikeSlabEvidence h n z) + 14*(n:ℝ) + h))
      stop fuel 0 0 [] := by
  apply (stoppedGaussian_logWeight h hh.le fuel stop).trans
  apply payoff_mono
  intro n z
  exact ENNReal.ofReal_le_ofReal (charge_le_spikeSlab h hh n z)
end
end MatrixGames.EquilibriumCertificates
