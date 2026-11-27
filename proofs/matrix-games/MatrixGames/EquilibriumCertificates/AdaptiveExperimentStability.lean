import MatrixGames.EquilibriumCertificates.AdaptiveObservationLaw

/-! # Perturbing the observation law of an adaptive learner

A bound on all one-observation tests in the unit interval costs at most
one copy per actual query. The bound holds for every private-seed rule
and every test of the entire observable history up to a fixed horizon.
-/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ} {A B : Fin n→Fin m→ℝ} {c c' : ℝ≥0}

/-- One-sided discrepancy against all normalized nonnegative tests. -/
def TestBound {S : Type*} [MeasurableSpace S] (μ ν : Measure S) (a : ℝ≥0∞) : Prop :=
  ∀ f : S→ℝ≥0∞, Measurable f → (∀ x,f x≤1) → (∫⁻ x,f x ∂μ) ≤ (∫⁻ x,f x ∂ν)+a

private theorem fresh_test (P : Rule n m) (E : CellLaws A c) (t : ℕ)
    {f : Past→ℝ≥0∞} (mf : Measurable f) :
    Measurable (fun h => ∫⁻ y,f (appendObservation t h y) ∂E.marginal (P.cell t h)) := by
  let g (a : Cell n m) (h : Past) := ∫⁻ y,f (appendObservation t h y) ∂E.marginal a
  have mg (a) : Measurable (g a) := by
    letI := E.probability a
    exact (mf.comp (measurable_append t)).lintegral_prod_right'
  exact (measurable_from_prod_countable (f:=fun z : Past × Cell n m => g z.2 z.1) mg).comp
    (measurable_id.prodMk (P.cell_m t))

private theorem initial_law (P : Rule n m) (E : CellLaws A c) (F : CellLaws B c') :
    (law E).map (fun w => atStage P w 0) = (law F).map (fun w => atStage P w 0) := by
  let seed : ℝ→Past := fun u => (u, fun _ => 0)
  have ms : Measurable seed := measurable_id.prodMk measurable_const
  change (law E).map (seed ∘ fun w => w none) = (law F).map (seed ∘ fun w => w none)
  rw [←Measure.map_map ms (measurable_pi_apply _),←Measure.map_map ms (measurable_pi_apply _),
    marginal_map,marginal_map]
  rfl

theorem adaptive_test_bound (P : Rule n m) (E : CellLaws A c) (F : CellLaws B c')
    {a : ℝ≥0∞} (localBound : ∀ u,TestBound (E.marginal u) (F.marginal u) a) (N : ℕ) :
    TestBound ((law E).map (fun w => atStage P w N)) ((law F).map (fun w => atStage P w N))
      (N*a) := by
  induction N with
  | zero =>
    rw [initial_law P E F]
    simp only [Nat.cast_zero,zero_mul,TestBound,add_zero]
    exact fun _ _ _ => le_rfl
  | succ t ih =>
    intro f mf bounded
    let g (h : Past) := ∫⁻ y, f (appendObservation t h y) ∂F.marginal (P.cell t h)
    have mg : Measurable g := fresh_test P F t mf
    have gb (h : Past) : g h≤1 := by
      letI := F.probability (P.cell t h)
      exact (lintegral_mono fun y => bounded (appendObservation t h y)).trans_eq (by simp)
    have h (u : Past) := localBound (P.cell t u) (fun y => f (appendObservation t u y))
      (mf.comp ((measurable_append t).comp (measurable_const.prodMk measurable_id))) (fun y => bounded _)
    have step := lintegral_mono (μ:=(law E).map (fun w => atStage P w t)) h
    haveI : IsProbabilityMeasure ((law E).map (fun w => atStage P w t)) :=
      isProbabilityMeasure_map (measurable_atStage P t).aemeasurable
    rw [lintegral_map mf (measurable_atStage P _),lintegral_map mf (measurable_atStage P _),
      stage_lintegral P E t f mf, stage_lintegral P F t f mf]
    change _ ≤ (∫⁻ h,g h ∂(law F).map (fun w => atStage P w t))+↑(t+1)*a
    calc
      _ ≤ ∫⁻ h,g h+a ∂(law E).map (fun w => atStage P w t) := step
      _ = (∫⁻ h,g h ∂(law E).map (fun w => atStage P w t))+a := by
        rw [lintegral_add_right _ measurable_const]; simp
      _ ≤ _ := by
        calc
          _ ≤ ((∫⁻ h,g h ∂(law F).map (fun w => atStage P w t))+t*a)+a := add_le_add_right (ih g mg gb) _
          _ = _ := by push_cast; ring

/-- Every Borel event on histories satisfies the same perturbation bound,
including a first return with a particular property before the deadline. -/
theorem adaptive_event_bound (P : Rule n m) (E : CellLaws A c) (F : CellLaws B c') {a : ℝ≥0∞}
    (localBound : ∀ u,TestBound (E.marginal u) (F.marginal u) a) (N : ℕ)
    {S : Set Past} (ms : MeasurableSet S) :
    (law E) ((fun w => atStage P w N) ⁻¹' S) ≤ (law F) ((fun w => atStage P w N) ⁻¹' S)+N*a := by
  have r := adaptive_test_bound P E F localBound N (S.indicator (fun _ => 1))
    (measurable_const.indicator ms) (fun x => by by_cases hx : x∈S <;> simp [hx])
  simpa [lintegral_indicator ms,Measure.map_apply (measurable_atStage P N) ms] using r

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
