import MatrixGames.EquilibriumCertificates.TranscriptLikelihood

/-! # Recovering the original first recommendation from a capped history -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {n m : ℕ}

/-- A stop occurred strictly before the given number of observed decision times. -/
def seenStop (P : Rule n m) (k : ℕ) (x : Past) : Prop :=
  ∃ j : Fin k, P.halt j (pastPrefix j x) = true

theorem seenStop_measurable (P : Rule n m) (k : ℕ) : MeasurableSet (seenStop P k) := by
  change MeasurableSet {x | ∃ j : Fin k, P.halt j (pastPrefix j x) = true}
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion (fun j => ((P.halt_m j).comp (measurable_pastPrefix j)) (measurableSet_singleton true))

/-- The first answer through stage H, or the supplied fallback if that decision
stage is reached without any return. -/
def cappedReport (P : Rule n m) (fallback : Answer n m) (H : ℕ) (x : Past) : Answer n m := by
  classical
  exact Nat.rec (if P.halt 0 (pastPrefix 0 x) then P.advice 0 (pastPrefix 0 x) else fallback)
    (fun t prev => if seenStop P (t+1) x then prev else
      if P.halt (t+1) (pastPrefix (t+1) x) then P.advice (t+1) (pastPrefix (t+1) x) else fallback) H

theorem measurable_cappedReport (P : Rule n m) (fallback : Answer n m) (H : ℕ) :
    Measurable (cappedReport P fallback H) := by
  classical
  induction H with
  | zero =>
    exact ((P.advice_m 0).comp (measurable_pastPrefix 0)).ite
      (((P.halt_m 0).comp (measurable_pastPrefix 0)) (measurableSet_singleton true)) measurable_const
  | succ t ih =>
    exact ih.ite (seenStop_measurable P (t+1)) (((P.advice_m _).comp (measurable_pastPrefix _)).ite
      (((P.halt_m _).comp (measurable_pastPrefix _)) (measurableSet_singleton true)) measurable_const)

private theorem first_recovered (P : Rule n m) (fallback : Answer n m) (x : Past) {u : ℕ}
    (st : P.halt u (pastPrefix u x) = true) (prev : ∀ j : Fin u, P.halt j (pastPrefix j x) ≠ true)
    (H : ℕ) (le : u≤H) :
    cappedReport P fallback H x = P.advice u (pastPrefix u x) := by
  classical
  induction H with
  | zero =>
    have : u=0 := by omega
    subst u
    simp [cappedReport,st]
  | succ t ih =>
    by_cases eq : u=t+1
    · subst u
      have e : ¬seenStop P (t+1) x := fun ⟨j,h⟩ => prev j h
      simp [cappedReport,e,st]
    · have le' : u≤t := by omega
      have e : seenStop P (t+1) x := ⟨⟨u,by omega⟩,st⟩
      simpa only [cappedReport,Nat.rec,if_pos e] using ih le'

theorem cappedReport_firstStop (P : Rule n m) (fallback : Answer n m) {u H : ℕ}
    (ω : Tape n m) (first : firstStop P u ω) (hu : u≤H) :
    cappedReport P fallback H (atStage P ω H) = P.advice u (atStage P ω u) := by
  have st : P.halt u (pastPrefix u (atStage P ω H)) = true := by rw [stage_prefix _ _ hu]; exact first.1
  have prev (j : Fin u) : P.halt j (pastPrefix j (atStage P ω H)) ≠ true := by
    rw [stage_prefix _ _ (j.isLt.le.trans hu)]
    exact first.2 j
  rw [first_recovered P fallback _ st prev H hu,stage_prefix _ _ hu]

/-- The history carries the original return flag as well as the recommendation. -/
theorem cappedReturn_iff (P : Rule n m) (ω : Tape n m) (H : ℕ) :
    seenStop P (H+1) (atStage P ω H) ↔ ∃ u, u≤H ∧ firstStop P u ω := by
  classical
  constructor
  · rintro ⟨j,h⟩
    have ex : ∃ t, stops P t ω := by
      refine ⟨j,?_⟩
      rw [stage_prefix P ω (by omega : (j:ℕ)≤H)] at h
      exact h
    let u := Nat.find ex
    have huj : u≤j := Nat.find_min' ex (by
      rw [stage_prefix P ω (by omega : (j:ℕ)≤H)] at h
      exact h)
    exact ⟨u,by omega,Nat.find_spec ex,fun i => Nat.find_min ex i.isLt⟩
  · rintro ⟨u,hu,hs⟩
    refine ⟨⟨u,by omega⟩,?_⟩
    simpa only [stage_prefix P ω hu] using hs.1

private theorem strategy_meas {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Fin n → ℝ}
    (hp : Measurable p) : MeasurableSet {x | IsStrategy (p x)} := by
  change MeasurableSet ({x | ∀ i, 0≤p x i} ∩ {x | ∑ i, p x i=1})
  rw [Set.setOf_forall]
  exact (MeasurableSet.iInter (fun i => measurableSet_le measurable_const (hp.eval (a:=i)))).inter
    (measurableSet_eq_fun (Finset.measurable_sum _ (fun i _ => hp.eval (a:=i))) measurable_const)

/-- A strategy-valued version of the readout on every possible history, including
malformed reports from arbitrary rules. Every genuine good returned answer is
preserved. -/
def validatedReport (P : Rule n m) (fallback : Answer n m) (H : ℕ) (x : Past) : Answer n m := by
  classical
  let a := cappedReport P fallback H x
  exact if IsStrategy a.1 ∧ IsStrategy a.2 then a else fallback

theorem measurable_validatedReport (P : Rule n m) (fallback : Answer n m) (H : ℕ) :
    Measurable (validatedReport P fallback H) :=
  (measurable_cappedReport P fallback H).ite
    ((strategy_meas (measurable_fst.comp (measurable_cappedReport P fallback H))).inter
      (strategy_meas (measurable_snd.comp (measurable_cappedReport P fallback H)))) measurable_const

theorem validatedReport_strategies (P : Rule n m) (fallback : Answer n m)
    (hf : IsStrategy fallback.1 ∧ IsStrategy fallback.2) (H : ℕ) (x : Past) :
    IsStrategy (validatedReport P fallback H x).1 ∧ IsStrategy (validatedReport P fallback H x).2 := by
  by_cases e : IsStrategy (cappedReport P fallback H x).1 ∧ IsStrategy (cappedReport P fallback H x).2
  · simpa only [validatedReport,if_pos e] using e
  · simpa only [validatedReport,if_neg e] using hf

theorem validatedReport_good_firstStop (P : Rule n m) (fallback : Answer n m) {u H : ℕ}
    {A : Fin n → Fin m → ℝ} {ε : ℝ} (ω : Tape n m) (first : firstStop P u ω) (hu : u≤H)
    (valid : Good A ε (P.advice u (atStage P ω u)).1 (P.advice u (atStage P ω u)).2) :
    validatedReport P fallback H (atStage P ω H) = P.advice u (atStage P ω u) := by
  have eq := cappedReport_firstStop P fallback ω first hu
  have ok : IsStrategy (cappedReport P fallback H (atStage P ω H)).1 ∧
      IsStrategy (cappedReport P fallback H (atStage P ω H)).2 := by rw [eq]; exact ⟨valid.1,valid.2.1⟩
  simpa only [validatedReport,if_pos ok] using eq

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
