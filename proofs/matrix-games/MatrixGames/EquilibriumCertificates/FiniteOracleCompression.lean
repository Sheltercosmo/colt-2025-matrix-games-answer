import MatrixGames.EquilibriumCertificates.ForwardFeedbackComparison
import MatrixGames.EquilibriumCertificates.FiniteTableOracle

/-! Simultaneous finite-table compression of a capped adaptive learner on every board and oracle. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Behavioral ReportLottery UniformSmoothing BlockContrast
open scoped ENNReal NNReal
noncomputable section
local instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
variable {n m N H : ℕ} {η r h ε γ : ℝ}

/-- The table depends only on the original rule and discretization. Risk and cost
are then controlled on every board under every admissible cell law. -/
theorem oracle_compression (P : Rule n m) (cap : before P H) (Hpos : 0<H)
    (W : Finset ℤ) (o : Cell n m→ℝ) (hr : 0<r) (small : r<η) (hp : 0<h)
    (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ) :
    ∃ T : Public (Cell n m) W n m N H, ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A (sqNN η)) (U : ℕ),
      let ν := fun t : Slots n m H => symbolLaw (gridEncoder W o h r hr) E t.2
      let d := (H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*η)))
      ENNReal.ofReal (observableRisk T ν (.failure A) ε) ≤
         law (admissibleCells E hr small) (error P A ε)+d+ENNReal.ofReal γ ∧
      ENNReal.ofReal (observableCost T ν ε U) ≤ expected P (admissibleCells E hr small) +
         H*d + U*jointLaw E r h H (outside W o h) := by
  letI := jitter_probability (half_pos hp)
  letI : IsProbabilityMeasure (withinLaw n m H h) := inferInstanceAs
    (IsProbabilityMeasure ((Measure.pi fun _ : Slots n m H => jitter (h/2)).prod seedLaw))
  let μ : ProbabilityMeasure (WithinSeed n m H) := ⟨withinLaw n m H h,inferInstance⟩
  let Q := compile P (gridReconstruction W o h H)
  obtain ⟨T,Tbound⟩ := finite_table_forward Q H μ he hg hN
  refine ⟨T,fun A E U => ?_⟩
  let ν := fun t : Slots n m H => symbolLaw (gridEncoder W o h r hr) E t.2
  letI (t : Slots n m H) : IsProbabilityMeasure (ν t) := by dsimp [ν]; infer_instance
  let ρ := (Measure.pi ν).prod (μ:Measure (WithinSeed n m H))
  let X := ledger P W o h H
  have fwd := forward_program P cap Hpos W o hr small hp E ε U
  have testset : {w | test (.failure A) ε (lastRecord Q H w.2 w.1).1 (lastRecord Q H w.2 w.1).2} =
      X ⁻¹' directBad A ε := by ext w; exact failed_probe A ε _
  obtain ⟨rr,cc⟩ := Tbound ν
  have risk := rr (.failure A)
  rw [testset] at risk
  change |observableRisk T ν (.failure A) ε - ρ.real (X ⁻¹' directBad A ε)| ≤ γ at risk
  have bound : observableRisk T ν (.failure A) ε ≤ ρ.real (X ⁻¹' directBad A ε) + γ :=
    sub_le_iff_le_add'.mp (abs_le.mp risk).2
  constructor
  · refine (ENNReal.ofReal_le_ofReal bound).trans ?_
    rw [ENNReal.ofReal_add measureReal_nonneg hg.le,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact add_le_add_right fwd.1 _
  · change ENNReal.ofReal (observableCost T ν ε U) ≤ _
    rw [cc,charge_lintegral]
    exact fwd.2

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
