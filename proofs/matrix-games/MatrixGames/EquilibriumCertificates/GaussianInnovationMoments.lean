import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic

/-! # Gaussian innovation moments for adaptive channel evidence

The unit-variance posterior increment has explicit second and fourth raw moments
at every starting value. A fourth-order potential controls the local cost of a
stopped channel. -/
namespace MatrixGames.EquilibriumCertificates
open MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology
noncomputable section

/-- Exact second and fourth moments under a translated unit-variance normal. -/
theorem translatedUnitGaussian_moments (z : ℝ) :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal z 1) = z ^ 2 + 1 ∧
    (∫ x : ℝ, x ^ 4 ∂gaussianReal z 1) = z ^ 4 + 6 * z ^ 2 + 3 := by
  let F : ℝ → ℝ := fun t => Real.exp (z * t + t ^ 2 / 2)
  have hM : mgf id (gaussianReal z 1) = F := by
    funext t
    simpa [F] using (mgf_gaussianReal (X := id) (μ := z) (v := 1) (p := gaussianReal z 1)
      (by simp) t)
  have hI : integrableExpSet id (gaussianReal z 1) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    apply mgf_pos_iff.mp
    rw [hM]
    exact Real.exp_pos _
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal z 1)) := by simp [hI]
  have hF (t : ℝ) : HasDerivAt F ((z + t) * F t) t := by
    have h := (((hasDerivAt_id t).const_mul z).add ((hasDerivAt_pow 2 t).div_const 2)).exp
    convert h using 1
    simp [F]
    ring
  have hlin (t : ℝ) : HasDerivAt (fun y => z + y) 1 t := by
    simpa using (hasDerivAt_id t).const_add z
  have h1 : iteratedDeriv 1 F = fun t => (z+t)*F t := by
    funext t
    simpa using (hF t).deriv
  have hP2 (t : ℝ) : HasDerivAt (fun y => (z+y)^2+1) (2*(z+t)) t := by
    simpa using ((hlin t).pow 2).add_const 1
  have hP3 (t : ℝ) : HasDerivAt (fun y => (z+y)^3+3*(z+y)) (3*(z+t)^2+3) t := by
    simpa using ((hlin t).pow 3).add ((hlin t).const_mul 3)
  have h2 : iteratedDeriv 2 F = fun t => ((z+t)^2+1)*F t := by
    rw [iteratedDeriv_succ,h1]
    funext t
    rw [((hlin t).mul (hF t)).deriv]
    ring
  have h3 : iteratedDeriv 3 F = fun t => ((z+t)^3+3*(z+t))*F t := by
    rw [iteratedDeriv_succ,h2]
    funext t
    rw [((hP2 t).mul (hF t)).deriv]
    ring
  have h4 : iteratedDeriv 4 F = fun t => ((z+t)^4+6*(z+t)^2+3)*F t := by
    rw [iteratedDeriv_succ,h3]
    funext t
    rw [((hP3 t).mul (hF t)).deriv]
    ring
  constructor
  · have H := iteratedDeriv_mgf_zero h0 2
    rw [hM, h2] at H
    simpa [F] using H.symm
  · have H := iteratedDeriv_mgf_zero h0 4
    rw [hM, h4] at H
    simpa [F] using H.symm
/-- Lyapunov function for the local Gaussian channel. Its fourth-order correction
absorbs the cost of adaptively choosing the count. -/
def channelPotential (h k z : ℝ) : ℝ :=
  (z ^ 2 - k) * Real.log (1 + h/k) - z ^ 4 / (3*k)

private theorem moment_integrability (z : ℝ) :
    Integrable (fun x : ℝ => x^2) (gaussianReal z 1) ∧
    Integrable (fun x : ℝ => x^4) (gaussianReal z 1) := by
  obtain ⟨m2,m4⟩ := translatedUnitGaussian_moments z
  constructor
  · by_contra ha
    rw [integral_undef ha] at m2
    nlinarith [sq_nonneg z]
  · by_contra ha
    rw [integral_undef ha] at m4
    nlinarith [sq_nonneg (z^2), sq_nonneg z]

theorem integrable_channelPotential (h k z : ℝ) :
    Integrable (channelPotential h k) (gaussianReal z 1) := by
  obtain ⟨i2,i4⟩ := moment_integrability z
  exact ((i2.sub (integrable_const k)).mul_const _).sub (i4.div_const _)

private theorem expectedPotential (h k z : ℝ) :
    (∫ x, channelPotential h k x ∂gaussianReal z 1) =
      (z^2 + 1 - k) * Real.log (1 + h/k) - (z^4 + 6*z^2 + 3)/(3*k) := by
  obtain ⟨i2,i4⟩ := moment_integrability z
  obtain ⟨m2,m4⟩ := translatedUnitGaussian_moments z
  unfold channelPotential
  have leftInt : Integrable (fun x : ℝ => (x^2-k)*Real.log (1+h/k)) (gaussianReal z 1) :=
    (i2.sub (integrable_const k)).mul_const _
  have rightInt : Integrable (fun x : ℝ => x^4/(3*k)) (gaussianReal z 1) := i4.div_const _
  rw [integral_sub leftInt rightInt,
      integral_mul_const, integral_sub i2 (integrable_const k), integral_div, m2,m4]
  simp

private theorem weight_drop (h k : ℝ) (hh : 0 ≤ h) (hk : 1 ≤ k) :
    0 ≤ Real.log (1+h/k) - Real.log (1+h/(k+1)) ∧
    Real.log (1+h/k) - Real.log (1+h/(k+1)) ≤ 2/(k+1) := by
  have kp : 0 < k := by linarith
  have sp : 0 < k+1 := by linarith
  have ap : 0 < 1+h/k := by positivity
  have bp : 0 < 1+h/(k+1) := by positivity
  constructor
  · apply sub_nonneg.2
    apply Real.log_le_log bp
    have := div_le_div_of_nonneg_left hh kp (by linarith : k ≤ k+1)
    linarith
  · rw [← Real.log_div (ne_of_gt ap) (ne_of_gt bp)]
    apply (Real.log_le_sub_one_of_pos (div_pos ap bp)).trans
    apply sub_le_iff_le_add.2
    apply (div_le_iff₀ bp).2
    have hn : 0 ≤ k-1 := by linarith
    calc
      1+h/k = (2/(k+1)+1)*(1+h/(k+1)) -
          (2/(k+1) + h*(k-1)/(k*(k+1)^2)) := by
        field_simp [ne_of_gt kp,ne_of_gt sp]
        ring
      _ ≤ _ := sub_le_self _ (by positivity)

private theorem fourthPotentialStep (z k : ℝ) (hk : 1 ≤ k) :
    (z^4+6*z^2+3)/(k+1) - z^4/k ≤
      -(z^2/(k+1))^2 + 6*(z^2/(k+1)) + 3 := by
  have kp : 0 < k := by linarith
  have sp : 0 < k+1 := by linarith
  calc
    _ = (-(z^2/(k+1))^2 + 6*(z^2/(k+1)) + 3) -
        (z^4/(k*(k+1)^2) + 3*k/(k+1)) := by
      field_simp [ne_of_gt kp,ne_of_gt sp]
      ring
    _ ≤ _ := sub_le_self _ (by positivity)

/-- Under the Gaussian transition from the current sum, the potential loses at most
thirteen per additional observation, uniformly in the channel state. -/
theorem gaussianChannel_oneStep (h k z : ℝ) (hh : 0 ≤ h) (hk : 1 ≤ k) :
    channelPotential h k z - 13 ≤
      ∫ x, channelPotential h (k+1) x ∂gaussianReal z 1 := by
  rw [expectedPotential,channelPotential]
  obtain ⟨d0,d1⟩ := weight_drop h k hh hk
  have h4 := fourthPotentialStep z k hk
  have hd : (z^2-k) * (Real.log (1+h/k)-Real.log (1+h/(k+1))) ≤ 2*(z^2/(k+1)) := by
    have h1 := mul_le_mul_of_nonneg_left d1 (sq_nonneg z)
    have h2 := mul_nonneg (show 0 ≤ k by linarith) d0
    nlinarith [show (z^2)*(2/(k+1))=2*(z^2/(k+1)) by ring]
  have eq1 : z^4/(3*k) = (z^4/k)/3 := by ring
  have eq2 : (z^4+6*z^2+3)/(3*(k+1)) = ((z^4+6*z^2+3)/(k+1))/3 := by
    rw [div_div, mul_comm 3]
  rw [eq1,eq2]
  nlinarith [sq_nonneg (z^2/(k+1)-6)]

/-- At the empty record the initial increment has the same drift bound. -/
theorem gaussianChannel_firstStep (h : ℝ) :
    channelPotential h 0 0 - 13 ≤ ∫ x, channelPotential h 1 x ∂gaussianReal 0 1 := by
  rw [expectedPotential, channelPotential]
  norm_num
open scoped ENNReal

/-- Evaluate an arbitrary history-dependent stopping decision up to a deterministic
horizon. The history stores successive channel sums newest first. Given the current
sum `z`, the next sum has exactly the law `N(z,1)`. -/
def stoppedGaussianPayoff (payoff : ℕ → ℝ → ℝ≥0∞) (stop : List ℝ → Bool) :
    ℕ → ℕ → ℝ → List ℝ → ℝ≥0∞
  | 0, k, z, _ => payoff k z
  | fuel+1, k, z, hist =>
    if stop hist then payoff k z else
      ∫⁻ x, stoppedGaussianPayoff payoff stop fuel (k+1) x (x::hist) ∂gaussianReal z 1

theorem ofReal_integral_le_positivePart {f : ℝ → ℝ} {μ : Measure ℝ}
    (hi : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have mono := integral_mono hi hi.pos_part (fun x => le_max_left (f x) 0)
  refine (ENNReal.ofReal_le_ofReal mono).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi.pos_part
    (ae_of_all _ fun x => le_max_right (f x) 0)]
  apply lintegral_mono
  intro x
  by_cases hx : f x ≤ 0
  · simp [max_eq_right hx, ENNReal.ofReal_of_nonpos hx]
  · simp [max_eq_left (le_of_not_ge hx)]

/-- Nonnegative terminal charge combining the centered log weight and the sampling
cost. The offset `h` makes it nonnegative since `k*log(1+h/k) ≤ h`. -/
def stoppedEvidenceCharge (h : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  (z^2-k)*Real.log (1+h/k) + 13*k + h

theorem stoppedEvidenceCharge_nonneg (h : ℝ) (hh : 0 ≤ h) (k : ℕ) (z : ℝ) :
    0 ≤ stoppedEvidenceCharge h k z := by
  unfold stoppedEvidenceCharge
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hh
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have t : 0 ≤ h / (k : ℝ) := by positivity
  have lp : 0 ≤ Real.log (1+h/(k:ℝ)) := Real.log_nonneg (by linarith)
  have lu : Real.log (1+h/(k:ℝ)) ≤ h/(k:ℝ) := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1+h/(k:ℝ))
  have tmp := mul_le_mul_of_nonneg_right lu kp.le
  rw [div_mul_cancel₀ _ kp.ne'] at tmp
  nlinarith [mul_nonneg (sq_nonneg z) lp]

private theorem potential_le_charge (h : ℝ) (k : ℕ) (z : ℝ) :
    channelPotential h k z + (13*(k:ℝ)+h) ≤ stoppedEvidenceCharge h k z := by
  unfold channelPotential stoppedEvidenceCharge
  have : 0 ≤ z^4/(3*(k:ℝ)) := by positivity
  linarith

private theorem stoppedGaussian_drift (h : ℝ) (hh : 0 ≤ h) (fuel k : ℕ)
    (stop : List ℝ → Bool) (hist : List ℝ) (z : ℝ) (hz : k = 0 → z = 0) :
    ENNReal.ofReal (channelPotential h k z + (13*(k:ℝ)+h)) ≤
      stoppedGaussianPayoff (fun n x => ENNReal.ofReal (stoppedEvidenceCharge h n x))
        stop fuel k z hist := by
  induction fuel generalizing k z hist with
  | zero => exact ENNReal.ofReal_le_ofReal (potential_le_charge h k z)
  | succ fuel ih =>
    simp only [stoppedGaussianPayoff]
    split
    · exact ENNReal.ofReal_le_ofReal (potential_le_charge h k z)
    · have step : channelPotential h k z - 13 ≤
          ∫ x, channelPotential h ((k:ℝ)+1) x ∂gaussianReal z 1 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [hz rfl]
          simpa using gaussianChannel_firstStep h
        · exact gaussianChannel_oneStep _ _ _ hh (by exact_mod_cast hk)
      let C : ℝ := 13*((k:ℝ)+1)+h
      have hi := (integrable_channelPotential h ((k:ℝ)+1) z).add
        (integrable_const (μ := gaussianReal z 1) C)
      have lower : channelPotential h k z + (13*(k:ℝ)+h) ≤
          ∫ x, (channelPotential h ((k:ℝ)+1) x + C) ∂gaussianReal z 1 := by
        rw [integral_add (integrable_channelPotential _ _ _) (integrable_const C)]
        simp [C]
        linarith
      refine ((ENNReal.ofReal_le_ofReal lower).trans
        (ofReal_integral_le_positivePart hi)).trans ?_
      apply lintegral_mono
      intro x
      simpa [C] using ih (k+1) (x::hist) x (by omega)

/-- Bounded stopping estimate for one Gaussian channel. For any stopping rule the
expected terminal charge is at least its initial offset. Equivalently, the centered
log-weight loss is at most thirteen times the expected number of observations. -/
theorem stoppedGaussian_logWeight (h : ℝ) (hh : 0 ≤ h) (fuel : ℕ) (stop : List ℝ → Bool) :
    ENNReal.ofReal h ≤ stoppedGaussianPayoff
      (fun k z => ENNReal.ofReal (stoppedEvidenceCharge h k z)) stop fuel 0 0 [] := by
  simpa [channelPotential] using stoppedGaussian_drift h hh fuel 0 stop [] 0 (by simp)
end
end MatrixGames.EquilibriumCertificates
