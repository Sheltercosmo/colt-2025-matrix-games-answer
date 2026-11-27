import MatrixGames.EquilibriumCertificates.PayoffScaleEquivariance
import MatrixGames.EquilibriumCertificates.UnitCertificateLowerBound
import MatrixGames.EquilibriumCertificates.PointwiseLearningBounds

/-! # Instance complexity of learning an approximate equilibrium

The operational pointwise cost ranges over globally correct adaptive rules.
For every positive proxy, in dimensions at least two and at confidence at
least 90 percent, it is comparable to the same explicit certificate envelope
with universal constants. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ}

theorem pointwise_envelope_lower [Nontrivial (Fin n)] [Nontrivial (Fin m)] [NeZero n] [NeZero m]
    (A : Fin n → Fin m → ℝ) {c : ℝ≥0} (hc : 0<c) {ε δ : ℝ}
    (hε : 0<ε) (hδ : 0<δ) (small : δ≤1/10) :
    certificateEnvelope A ε (sqrt c) (ENNReal.ofReal (log (1/δ))) ≤
      ENNReal.ofReal extractionConstant * pointwise A c ε δ := by
  have pos : 0<sqrt c := sqrt_pos.mpr (by exact_mod_cast hc)
  have hh := unit_certificate_lower (normalizedBoard A c) (div_pos hε pos) hδ small
  rw [pointwise_normalize A hc ε δ] at hh
  exact (envelope_normalize A hc ε _).ge.trans hh

theorem pointwise_envelope_upper [NeZero n] [NeZero m]
    (A : Fin n → Fin m → ℝ) {c : ℝ≥0} (hc : 0<c) {ε δ : ℝ}
    (hε : 0<ε) (hδ : 0<δ) (small : δ≤1/10) :
    pointwise A c ε δ ≤ 27648*certificateEnvelope A ε (sqrt c) (ENNReal.ofReal (log (1/δ))) := by
  have logs := confidence_log_le hδ small
  have en := ENNReal.ofReal_le_ofReal logs
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_ofNat] at en
  unfold certificateEnvelope
  rw [ENNReal.mul_iInf_of_ne (by norm_num : (27648:ℝ≥0∞)≠0) (by norm_num : (27648:ℝ≥0∞)≠⊤)]
  apply le_iInf
  intro x
  apply (NamedFamily.pointwise_named_upper x hε hc hδ (by linarith)).trans
  rw [mul_add,←mul_assoc]
  apply add_le_add (mul_le_mul_right' (by norm_num : (24:ℝ≥0∞)≤27648) _)
  apply mul_le_mul_right'
  apply (mul_le_mul_left' en 9216).trans
  rw [←mul_assoc]
  norm_num

/-- Both bounds use one confidence multiplier, one envelope, and the actual
unit-independent operational optimum. -/
theorem pointwise_certificate_bounds [Nontrivial (Fin n)] [Nontrivial (Fin m)] [NeZero n] [NeZero m]
    (A : Fin n → Fin m → ℝ) {c : ℝ≥0} (hc : 0<c) {ε δ : ℝ}
    (hε : 0<ε) (hδ : 0<δ) (small : δ≤1/10) :
    let Γ := certificateEnvelope A ε (sqrt c) (ENNReal.ofReal (log (1/δ)))
    Γ ≤ ENNReal.ofReal extractionConstant * pointwise A c ε δ ∧
      pointwise A c ε δ ≤ 27648*Γ :=
  ⟨pointwise_envelope_lower A hc hε hδ small,pointwise_envelope_upper A hc hε hδ small⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
