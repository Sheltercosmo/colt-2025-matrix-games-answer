import MatrixGames.EquilibriumCertificates.LatticeReconstructionPath
import MatrixGames.EquilibriumCertificates.LatticeNetLearner
import MatrixGames.EquilibriumCertificates.LatticeFeedbackChannel

/-! # Integer inputs and private reconstruction seeds under the true sampling law -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Function ObservationBins UniformSmoothing BlockContrast
open scoped ENNReal NNReal
noncomputable section
variable {n m H : ℕ} [NeZero n] [NeZero m] {η ξ : ℚ} {r h : ℝ}
local instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

def integerReconstruction (o : Cell n m→ℝ) (h : ℝ) (H : ℕ) :
    Reconstruction n m ℤ (WithinSeed n m H) where
  seed := Prod.snd
  seed_m := measurable_snd
  read t w := edge (o w.2.1) h w.2.2+h/2+(if ht : t<H then w.1.1 (⟨t,ht⟩,w.2.1) else 0)
  read_m t := by
    apply Measurable.add
    · exact (measurable_of_countable (fun p : Cell n m × ℤ => edge (o p.1) h p.2+h/2)).comp measurable_snd
    · by_cases ht : t<H
      · simp only [dif_pos ht]
        exact measurable_from_prod_countable (fun p : Cell n m × ℤ => (measurable_pi_apply ((⟨t,ht⟩,p.1) : Slots n m H)).comp measurable_fst)
      · simp [ht,measurable_const]

def integerInput (o : Cell n m→ℝ) (h : ℝ) (w : Slots n m H→ℝ) (t : Slots n m H) :
    Option ℤ := some (index (o t.2) h (w t))

/-- Private in-bin positions and the original uniform seed produce one law
of contingent plans. This law is shared by all input boards and noise laws. -/
def reconstructedLawOfPlans (P : Rule n m) (o : Cell n m→ℝ) (hp : 0<h) (H : ℕ) :
    ProbabilityMeasure (GamePlan n m) := by
  letI := jitter_probability (half_pos hp)
  letI : IsProbabilityMeasure (withinLaw n m H h) := inferInstanceAs (IsProbabilityMeasure ((Measure.pi fun _ : Slots n m H => jitter (h/2)).prod seedLaw))
  exact ⟨(withinLaw n m H h).map (reconstructedPlan P (integerReconstruction o h H)),
    isProbabilityMeasure_map (reconstructedPlan_m P _).aemeasurable⟩

theorem joint_integer_law (P : Rule n m) (ep : 0<η) (xp : 0<ξ)
    (i : LevelEnvironment n m η ξ) (o : Cell n m→ℝ) (hp : 0<h) (rp : 0<r) (ε : ℝ) (H : ℕ) :
    let E := netOracle i.1 ep xp i.2
    let G := levelGame ep xp o hp rp i
    MeasurePreserving (fun w : JointInput n m H => (integerInput o h w.1,reconstructedPlan P (integerReconstruction o h H) w.2))
      (jointLaw E r h H) ((arrayLaw (G.experiment ε) H).prod (reconstructedLawOfPlans P o hp H:Measure (GamePlan n m))) := by
  let E := netOracle i.1 ep xp i.2
  let G := levelGame ep xp o hp rp i
  let μ (t : Slots n m H) := smoothedLaw (E.marginal t.2) id r
  letI (t : Slots n m H) := E.probability t.2
  letI (t : Slots n m H) : IsProbabilityMeasure (μ t) := smoothed_probability measurable_id rp
  letI := jitter_probability (half_pos hp)
  letI : IsProbabilityMeasure (withinLaw n m H h) := inferInstanceAs (IsProbabilityMeasure ((Measure.pi fun _ : Slots n m H => jitter (h/2)).prod seedLaw))
  let D := integerReconstruction o h H
  have privateDraw : MeasurePreserving (reconstructedPlan P D) (withinLaw n m H h)
      (reconstructedLawOfPlans P o hp H:Measure (GamePlan n m)) := ⟨reconstructedPlan_m P D,rfl⟩
  have coord (t : Slots n m H) : MeasurePreserving (fun x => some (index (o t.2) h x)) (μ t)
      (optionBins (G.experiment ε) t.2) := by
    have mi := index_measurable (o t.2) h
    have eq := latticeGame_law ep xp i.1 i.2 o hp rp ε t.2
    rw [integer_encoder_law,binLaw,Measure.map_map some_m mi] at eq
    exact ⟨some_m.comp mi,eq⟩
  exact (measurePreserving_pi _ _ coord).prod privateDraw

/-- The integer input and the reconstructed payoff tape agree along the
learner's full adaptive path, including simplex repair on direct returns. -/
theorem joint_integer_path (P : Rule n m) (o : Cell n m→ℝ) (h : ℝ) (w : JointInput n m H) :
    let plan := reconstructedPlan P (integerReconstruction o h H) w.2
    let b := integerInput o h w.1
    let out := lastRecord (planProgram H) H plan b
    let v := restore H (realInputs o h w)
    (out.1:ℝ≥0∞)≤count P v ∧
      ∀ x,out.2=some x → firstStop P out.1 v ∧ x=asAnswer (repair (P.advice out.1 (atStage P v out.1))) := by
  dsimp only
  rw [planProgram_record]
  apply reconstructed_play
  · exact Prod.ext rfl (by funext j; simp [decodePast,publicPath,atStage,history])
  · intro j; exact Fin.elim0 j
  · intro t a lt
    have less : t<H := by simpa using lt
    exact ⟨index (o a) h (w.1 (⟨t,less⟩,a)),by simp [extend,integerInput,less],
      by simp [integerReconstruction,restore,realInputs,ObservationBins.midpoint,less]⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
