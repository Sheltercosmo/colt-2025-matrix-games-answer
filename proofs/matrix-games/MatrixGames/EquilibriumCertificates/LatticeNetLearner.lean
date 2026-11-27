import MatrixGames.EquilibriumCertificates.LatticeFallbackLearner
import MatrixGames.EquilibriumCertificates.UnboundedLatticeObservations

/-! # Operational guarantee for the explicit unbounded lattice and rational noise net -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory FiniteExperiment FiniteExperiment.Lattice BlockContrast
open scoped NNReal ENNReal
noncomputable section
variable {n m H : ℕ} [NeZero n] [NeZero m] {η ξ : ℚ} {ε δ β γ v h r : ℝ}

abbrev LevelEnvironment (n m : ℕ) (η ξ : ℚ) := (Fin n→Fin m→ℝ)×(Cell n m→NetMember η ξ)

def levelGame (ep : 0<η) (xp : 0<ξ) (o : Cell n m→ℝ) (hp : 0<h) (rp : 0<r)
    (i : LevelEnvironment n m η ξ) : BinnedGame n m := latticeGame ep xp i.1 i.2 o hp rp

/-- The public integer encoder and the same rule handle every admissible original
noise law on every real board, including boards of arbitrarily large norm. -/
theorem explicit_lattice_learner (ep : 0<η) (xp : 0<ξ) (o : Cell n m→ℝ) (hp : 0<h) (rp : 0<r)
    (Hpos : 0<H) (he : 0<ε) (gp : 0<γ) {k : ℕ} (kp : 0<k)
    (sweep : 8*(η:ℝ)^2*Real.log (2*n*m/γ) ≤ (k:ℝ)*ε^2)
    (cert : feasible (fun i => (levelGame ep xp o hp rp i).experiment ε)
      (fun i => (pointwise i.1 (sqNN (η:ℝ)) ε δ).toReal) H v β) :
    let c := sqNN (η:ℝ)
    let d := Fintype.card (Slots n m H)*ENNReal.ofReal ((ξ:ℝ)/(2*r))
    ∃ P : Rule n m, (∀ w,∃ u,firstStop P u w) ∧ ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A c),
      law E (error P A ε)≤ ENNReal.ofReal β+d+ENNReal.ofReal γ ∧
      expected P E≤(1+(sweepLength n m k:ℝ≥0∞)/H)*
        (ENNReal.ofReal (v*(pointwise A c ε δ).toReal)+H*d) := by
  have ep' : 0<(η:ℝ) := by exact_mod_cast ep
  have cp : 0<sqNN (η:ℝ) := sq_pos_of_pos ep'
  apply implement_lattice_budget (levelGame ep xp o hp rp) (integerEncoder o h r rp)
    (fun _ _ => Option.some_ne_none _) Hpos cp he gp kp sweep _ _ cert
  intro A E
  obtain ⟨d,close⟩ := unbounded_net_assignment ep xp E
  refine ⟨(A,d),rfl,fun q => ?_⟩
  simpa only [levelGame,optionBins,←latticeGame_law ep xp A d o hp rp ε q] using (close o h r rp q).1

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
