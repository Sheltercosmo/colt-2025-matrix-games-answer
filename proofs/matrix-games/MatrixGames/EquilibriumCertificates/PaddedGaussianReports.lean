import MatrixGames.EquilibriumCertificates.GaussianAugmentation
import MatrixGames.EquilibriumCertificates.CappedReports
import MatrixGames.EquilibriumCertificates.GaussianRiskTransfer

/-! # One fixed-horizon transcript carrying the original report and the augmented estimate -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Augmentation
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- The same strategy-valued saved recommendation is used in every shifted
environment. Preservation only uses the original report's strategy constraints. -/
def savedRule (P : Rule n m) (fallback : Answer n m) (H : ℕ) (s : ℝ) : Rule n m :=
  augmentedRule P H s (validatedReport P fallback H) (measurable_validatedReport P fallback H)

def savedPair (P : Rule n m) (fallback : Answer n m) (H : ℕ) (x : Past) : Answer n m :=
  validatedReport P fallback H (pastPrefix H x)

def genuine (P : Rule n m) (H : ℕ) (x : Past) : Prop := seenStop P (H+1) (pastPrefix H x)

def savedEstimate (P : Rule n m) (fallback : Answer n m) (H : ℕ) (s : ℝ)
    (b : Fin n → ℝ) : Past → ℝ := reportedBaseline H s b (validatedReport P fallback H)

omit [NeZero n] [NeZero m] in
theorem measurable_savedPair (P : Rule n m) (fallback : Answer n m) (H : ℕ) :
    Measurable (savedPair P fallback H) :=
  (measurable_validatedReport P fallback H).comp (measurable_pastPrefix H)

omit [NeZero n] [NeZero m] in
theorem measurable_genuine (P : Rule n m) (H : ℕ) : MeasurableSet (genuine P H) :=
  (measurable_pastPrefix H) (seenStop_measurable P (H+1))

omit [NeZero n] [NeZero m] in
theorem measurable_savedEstimate (P : Rule n m) (fallback : Answer n m) (H : ℕ) (s : ℝ) (b : Fin n → ℝ) :
    Measurable (savedEstimate P fallback H s b) :=
  measurable_reportedBaseline H s b _ (measurable_validatedReport P fallback H)

theorem saved_prefix (P : Rule n m) (f : Answer n m) (H : ℕ) (s : ℝ) (ω : Tape n m) :
    pastPrefix H (atStage (savedRule P f H s) ω (H+capacity s n)) = atStage P ω H := by
  rw [stage_prefix _ _ (Nat.le_add_right H _)]
  exact augmented_stage P H s _ _ ω H le_rfl

/-- Any returned good answer with a chosen reference property also passes
that property on the very same padded history. Apply this to either heavy
side in the robust-report dichotomy. -/
theorem returnedBy_subset_saved (P : Rule n m) (f : Answer n m) (H : ℕ) (s : ℝ)
    {A : Fin n → Fin m → ℝ} {ε : ℝ} (R : Answer n m → Prop)
    (good : ∀ x, R x → Good A ε x.1 x.2) :
    returnedBy P H R ⊆ {ω | let x := atStage (savedRule P f H s) ω (H+capacity s n)
      genuine P H x ∧ R (savedPair P f H x)} := by
  rintro ω ⟨u,hu,prop⟩
  have le : (u:ℕ)≤H := by omega
  simp only [genuine,savedPair,saved_prefix]
  exact ⟨(cappedReturn_iff P ω H).2 ⟨u,le,hu⟩,by
    rwa [validatedReport_good_firstStop P f ω hu le (good _ prop)]⟩

/-- On a genuine return, a bad padded recommendation implies a direct error
of the original procedure on the original tape under that same matrix. -/
theorem saved_error_subset (P : Rule n m) (f : Answer n m) (H : ℕ) (s : ℝ)
    (B : Fin n → Fin m → ℝ) (ε : ℝ) :
    {ω | let x := atStage (savedRule P f H s) ω (H+capacity s n)
      genuine P H x ∧ ¬ Good B ε (savedPair P f H x).1 (savedPair P f H x).2} ⊆ error P B ε := by
  intro ω z
  simp only [genuine,savedPair,saved_prefix] at z
  obtain ⟨u,le,hu⟩ := (cappedReturn_iff P ω H).1 z.1
  refine ⟨u,hu,?_⟩
  intro opt
  apply z.2
  rwa [validatedReport_good_firstStop P f ω hu le opt]

/-- Uniform validity of the original procedure holds on the saved output
under each fixed alternative, for every admissible noise law. -/
theorem saved_error_probability (P : Rule n m) (f : Answer n m) (H : ℕ) (s : ℝ)
    {ε δ : ℝ} {c : ℝ≥0} (hc : globallyCorrect P c ε δ) (B : Fin n → Fin m → ℝ) (E : CellLaws B c) :
    law E {ω | let x := atStage (savedRule P f H s) ω (H+capacity s n)
      genuine P H x ∧ ¬Good B ε (savedPair P f H x).1 (savedPair P f H x).2} ≤ ENNReal.ofReal δ :=
  (measure_mono (saved_error_subset P f H s B ε)).trans (hc B E).2

/-- The observable rescued baseline is evaluated on the same deterministic
horizon as the posterior and the row scores, for every fixed shift vector. -/
theorem padded_C2 (P : Rule n m) (f : Answer n m) (hf : IsStrategy f.1 ∧ IsStrategy f.2)
    (H : ℕ) (A : Fin n → Fin m → ℝ) (θ : Fin n → ℝ) {s r δ : ℝ}
    (hs : 0<s) (hr : 0≤r) (hδ : 0<δ) (budget : Real.log (2000/δ^3) ≤ r^2*s/32) :
    let E := gaussianCells (fun i j => A i j+θ i)
    law E {ω | let x := atStage (savedRule P f H s) ω (H+capacity s n)
      r/4 < |savedEstimate P f H s (fun i => A i 0) x - ∑ i, (savedPair P f H x).1 i*θ i|} ≤
      ENNReal.ofReal ((1/1000)*δ^3) := by
  let v := validatedReport P f H
  let mv := measurable_validatedReport P f H
  have valid (x : Past) : IsStrategy (v x).1 := (validatedReport_strategies P f hf H x).1
  have H0 := adaptive_baseline_tail P A θ (fun x => (v x).1) (measurable_fst.comp mv) valid
    hs (show 0≤r/4 by positivity) H univ MeasurableSet.univ
  simp only [mem_univ,true_and,preimage_univ,measure_univ,one_mul] at H0
  refine le_trans ?_ (H0.trans (ENNReal.ofReal_le_ofReal (baseline_delta_bound hδ budget)))
  apply measure_mono
  intro ω hw
  have le : totalQueries P H s v ω ≤ H+capacity s n :=
    Nat.add_le_add_left (allocation_le_capacity hs (valid _)) H
  change r/4 < |reportedBaseline H s (fun i => A i 0) v
    (atStage (augmentedRule P H s v mv) ω (H+capacity s n)) - ∑ i,
    (v (pastPrefix H (atStage (savedRule P f H s) ω (H+capacity s n)))).1 i*θ i| at hw
  rw [saved_prefix,observable_estimate_at_later_stage P H hs _ v mv valid ω _ le] at hw
  exact hw

/-- The precise baseline exception needed by the posterior comparison, under
each fixed alternative. It holds after intersection with any record event. -/
theorem padded_baseline_exception (P : Rule n m) (f : Answer n m) (hf : IsStrategy f.1 ∧ IsStrategy f.2)
    (H : ℕ) (A : Fin n → Fin m → ℝ) (θ : Fin n → ℝ) {s r δ : ℝ}
    (hs : 0<s) (hr : 0≤r) (hδ : 0<δ) (budget : Real.log (2000/δ^3) ≤ r^2*s/32) :
    let E := gaussianCells (fun i j => A i j+θ i)
    law E {ω | let x := atStage (savedRule P f H s) ω (H+capacity s n)
      |savedEstimate P f H s (fun i => A i 0) x| ≤ r/4 ∧ r < ∑ i, (savedPair P f H x).1 i*θ i} ≤
      ENNReal.ofReal ((1/1000)*δ^3) := by
  refine (measure_mono ?_).trans (padded_C2 P f hf H A θ hs hr hδ budget)
  intro ω z
  let x := atStage (savedRule P f H s) ω (H+capacity s n)
  let y := savedEstimate P f H s (fun i => A i 0) x
  let b := ∑ i, (savedPair P f H x).1 i*θ i
  change |y| ≤ r/4 ∧ r < b at z
  change r/4 < |y-b|
  have upper := (abs_le.mp z.1).2
  exact lt_abs.mpr (.inr (by linarith [z.2]))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Augmentation
