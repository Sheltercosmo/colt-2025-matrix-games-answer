import MatrixGames.EquilibriumCertificates.PointwiseCertificateTheorem
import MatrixGames.EquilibriumCertificates.CenteredCertificateGeometry

/-! # The cost of learning on the original random board

The benchmark is the actual infimum over globally correct learners on the
realized board. One event controls every confidence level in the stated range.
The payoff law may have atoms and its center may be any real number. -/
namespace GameUniqueness.EquilibriumCertificates
open MeasureTheory Real Filter Residual ActualSupport ActualDeletion
open scoped Topology ENNReal NNReal BigOperators
noncomputable section

theorem random_board_pointwise_complexity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b σ : ℝ) (sym : MeasurePreserving (fun x : ℝ => 2*b-x) μ μ)
    (second : Integrable (fun x : ℝ => (x-b)^2) μ) (hs : 0<σ)
    (var : (∫ x : ℝ, (x-b)^2 ∂μ) = σ^2) (ε : ℕ → ℝ) (c : ℝ≥0) (hc : 0<c)
    (he : ∀ n, 0<ε n) (rate : Tendsto (fun N : ℕ => ε N*sqrt N) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z |
      ∃ δ : ℝ, 0<δ ∧ δ≤1/10 ∧
      let N := n+1
      let L := ENNReal.ofReal (log (1/δ))
      let cost := AdaptiveExperiment.pointwise (readBoard z) c (ε N) δ
      ¬ (ENNReal.ofReal ((N:ℝ)^2/8) + L*ENNReal.ofReal ((c:ℝ)*N/(32*(ε N)^2)) ≤
        ENNReal.ofReal AdaptiveExperiment.extractionConstant*cost ∧
        cost ≤ 24*(N*N:ℕ) + 27648*L*ENNReal.ofReal ((c:ℝ)*((N:ℝ)+N)/(ε N)^2))})
      atTop (𝓝 0) := by
  have geom := shifted_random_board_certificate μ b σ sym second hs var ε (sqrt c) he rate
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ geom
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  let N := n+1
  letI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by dsimp [N]; omega)
  letI : IsProbabilityMeasure (law μ N N) := by unfold law; infer_instance
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro z ⟨δ,hd,small,bad⟩
  by_contra absent
  apply bad
  constructor
  · refine le_trans (b := certificateEnvelope (readBoard z) (ε N) (sqrt c) (ENNReal.ofReal (log (1/δ)))) ?_
        (AdaptiveExperiment.pointwise_envelope_lower _ hc (he N) hd small)
    apply le_iInf
    intro x
    have h : ((N:ℝ)^2/8 ≤ (footprint x:ℝ)) ∧
        (sqrt c)^2*N/(32*(ε N)^2) ≤ (precision (sqrt c) x).toReal :=
      not_not.mp (fun hx => absent ⟨x,hx⟩)
    refine add_le_add ?_ (mul_le_mul_left' ?_ _)
    · change ENNReal.ofReal ((N:ℝ)^2/8) ≤ (footprint x : ℝ≥0∞)
      exact (ENNReal.ofReal_le_ofReal h.1).trans_eq (by simp)
    · calc
        ENNReal.ofReal ((c:ℝ)*(N:ℝ)/(32*(ε N)^2)) =
            ENNReal.ofReal ((Real.sqrt (c:ℝ))^2*(N:ℝ)/(32*(ε N)^2)) :=
          congrArg (fun y : ℝ => ENNReal.ofReal (y*(N:ℝ)/(32*(ε N)^2)))
            (Real.sq_sqrt (show 0 ≤ (c:ℝ) from c.2)).symm
        _ ≤ _ := (ENNReal.ofReal_le_ofReal h.2).trans ENNReal.ofReal_toReal_le
  · exact rectangular_pointwise_upper (readBoard z) (he N) hc hd small

end
end GameUniqueness.EquilibriumCertificates
