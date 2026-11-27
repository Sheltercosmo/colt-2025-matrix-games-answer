import MatrixGames.EquilibriumCertificates.FreeCenterProfileFormula
import MatrixGames.EquilibriumCertificates.CompileVariableBlocks
import MatrixGames.EquilibriumCertificates.CalibratedProfileBounds
import MatrixGames.EquilibriumCertificates.CertifiedPriceBisection

/-! # Computing the calibrated competitive profile by closed ordered-ring decisions -/

namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment AdaptiveExperiment.FiniteChannel LocalProfile OracleBudget
open scoped ENNReal
variable {n m : ℕ} {η ε δ e : ℚ}

/-- The inner approximate pointwise problem and the outer local problem use
the same certified parameters and differ in their observation windows. -/
def experimentGrid (n m : ℕ) (η ε δ e : ℚ) (wide : Bool) : GridSpec :=
  let g := compute n m η ε δ e
  ⟨η,g.ξ,window (if wide then g.windowBins+padding g n m η e else g.windowBins),g.h,g.r,ε,δ+3*g.γ,
    sweepLength n m g.backup,g.horizon,g.reports⟩

def boxRadius (n m : ℕ) (η ε δ e : ℚ) : ℚ := (scanRadius (compute n m η ε δ e) n m η e:ℚ)+1

def calibratedQuery (n m : ℕ) (η ε δ e f : ℚ) : BlockFormula Empty :=
  profileCode n m (experimentGrid n m η ε δ e true) (experimentGrid n m η ε δ e false)
    (boxRadius n m η ε δ e) (2*e) f

def decideProfile (n m : ℕ) (η ε δ e f : ℚ) : Bool :=
  RealElimination.decideBlocks (calibratedQuery n m η ε δ e f)

theorem experimentGrid_valid (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) (wide : Bool) :
    (experimentGrid n m η ε δ e wide).Valid := by
  have cert := compute_certified n m yp ep dp acc
  exact ⟨yp,cert.ξpos,cert.hpos,cert.rpos⟩

theorem experimentGrid_confidence (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) (wide : Bool) :
    0≤(experimentGrid n m η ε δ e wide).confidence := by
  have cert := compute_certified n m yp ep dp acc
  exact add_nonneg dp.le (mul_nonneg (by norm_num) cert.γpos.le)

theorem inner_denominator (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) (B : Fin n→Fin m→ℝ) :
    (experimentGrid n m η ε δ e false).optimum (experimentGrid_valid yp ep dp acc false) B+
      ENNReal.ofReal ((2*e:ℚ):ℝ) = LocalProfile.denominator B yp ep dp acc := by
  simp [LocalProfile.denominator,plannedValue,plannedWindow,GridSpec.optimum,GridSpec.encoder,experimentGrid]

variable [NeZero n] [NeZero m]

theorem profile_calibrated (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :
    profile n m (experimentGrid n m η ε δ e true) (experimentGrid n m η ε δ e false)
      (experimentGrid_valid yp ep dp acc true) (experimentGrid_valid yp ep dp acc false)
      (boxRadius n m η ε δ e) (2*e)=calibratedValue n m yp ep dp acc := by
  unfold profile calibratedValue
  simp_rw [inner_denominator yp ep dp acc]
  simp [experimentGrid,boxRadius]

theorem decideProfile_iff (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) {f : ℚ} (fn : 0≤f) :
    decideProfile n m η ε δ e f=true ↔ calibratedValue n m yp ep dp acc≤ENNReal.ofReal (f:ℝ) := by
  rw [decideProfile,RealElimination.decideBlocks_iff,calibratedQuery,
    profileCode_iff _ _ (experimentGrid_valid yp ep dp acc true) (experimentGrid_valid yp ep dp acc false)
      _ _ _ (by positivity) (experimentGrid_confidence yp ep dp acc false) fn,profile_calibrated]

end GameUniqueness.EquilibriumCertificates.OrderedRing
