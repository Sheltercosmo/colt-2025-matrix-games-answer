import MatrixGames.EquilibriumCertificates.EvidenceConcentration

/-! The observed time and complete stopped prefix, including the censoring stratum. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.StoppedRecord
open MeasureTheory ProbabilityTheory Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal BigOperators
noncomputable section
variable {n m : ℕ}

open Classical in
def time (P : Rule n m) (T : ℕ) (ω : Tape n m) : Fin (T+1) :=
  let z : ∃ t,t=T ∨ stops P t ω := ⟨T,Or.inl rfl⟩
  ⟨Nat.find z,Nat.lt_succ_of_le (Nat.find_min' z (Or.inl rfl))⟩

def layer (P : Rule n m) (T : ℕ) (i : Fin (T+1)) : Set Past :=
  {x | ((i:ℕ)=T ∨ P.halt i x=true) ∧ ∀ j : Fin i, P.halt j (pastPrefix j x) ≠ true}

theorem layer_m (P : Rule n m) (T : ℕ) (i : Fin (T+1)) : MeasurableSet (layer P T i) := by
  have prev (j : Fin i) : MeasurableSet {x | P.halt j (pastPrefix j x) ≠ true} :=
    (((P.halt_m j).comp (measurable_pastPrefix j)) (measurableSet_singleton true)).compl
  change MeasurableSet ({x | (i:ℕ)=T ∨ P.halt i x=true} ∩ {x | ∀ j : Fin i, P.halt j (pastPrefix j x) ≠ true})
  rw [Set.setOf_forall]
  apply MeasurableSet.inter _ (.iInter prev)
  by_cases e : (i:ℕ)=T
  · simp [e]
  · simp only [e,false_or]
    exact (P.halt_m i) (measurableSet_singleton true)

theorem time_eq (P : Rule n m) (T : ℕ) (ω : Tape n m) (i : Fin (T+1)) :
    time P T ω=i ↔ atStage P ω i∈layer P T i := by
  classical
  let z : ∃ t,t=T ∨ stops P t ω := ⟨T,Or.inl rfl⟩
  have eq : (time P T ω:ℕ)=Nat.find z := rfl
  change _ ↔ (((i:ℕ)=T ∨ stops P i ω) ∧ ∀ j : Fin i, P.halt j (pastPrefix j (atStage P ω i)) ≠ true)
  simp only [stage_prefix P ω (Nat.le_of_lt (Fin.isLt _))]
  constructor
  · intro e
    have val : Nat.find z=i := eq.symm.trans (congrArg Fin.val e)
    refine ⟨val ▸ Nat.find_spec z,?_⟩
    intro j hj
    exact Nat.find_min z (j.isLt.trans_le val.ge) (Or.inr hj)
  · rintro ⟨yes,no⟩
    apply Fin.ext; rw [eq]
    apply le_antisymm (Nat.find_min' z yes)
    by_contra! less
    rcases Nat.find_spec z with cap | stop
    · have hi := i.isLt; omega
    · exact no ⟨_,less⟩ stop

theorem time_m (P : Rule n m) (T : ℕ) : Measurable (time P T) := by
  apply measurable_to_countable'; intro i
  convert (measurable_atStage P (i:ℕ)) (layer_m P T i) using 1
  ext ω; exact time_eq P T ω i

def observed (P : Rule n m) (T : ℕ) (ω : Tape n m) : Fin (T+1)×Past :=
  (time P T ω,atStage P ω (time P T ω))

theorem observed_m (P : Rule n m) (T : ℕ) : Measurable (observed P T) := by
  apply (time_m P T).prodMk
  exact (measurable_from_prod_countable (f:=fun z : Tape n m × Fin (T+1) => atStage P z.1 z.2)
    (fun i => measurable_atStage P i)).comp (measurable_id.prodMk (time_m P T))

theorem stopped_stats (P : Rule n m) (A : Fin n→Fin m→ℝ) {ι : Type*} [DecidableEq ι]
    (ch : Cell n m→ι) (i : ι) (T : ℕ) (ω : Tape n m) :
    let z := observed P T ω
    let xs := gaussianRecord P A ch z.1.val z.2
    stoppedChannelStats P A ch i T (atStage P ω T)=(recordCount xs i,recordSum xs i) := by
  let s := time P T ω
  have h := (time_eq P T ω s).mp rfl
  have alive : ∀ j : Fin s,¬stops P j ω := by
    intro j
    simpa only [stage_prefix P ω (Nat.le_of_lt j.isLt)] using h.2 j
  have same := stoppedStats_match_record P A ch i s ω alive
  change _=(recordCount (gaussianRecord P A ch s (atStage P ω s)) i,
    recordSum (gaussianRecord P A ch s (atStage P ω s)) i)
  rcases h.1 with cap|stop
  · rw [cap] at same ⊢; exact same
  · rw [stoppedStats_after_stop P A ch i ω stop T (Nat.le_of_lt_succ s.isLt)]
    exact same

/-- Integration by disjoint observable stopping strata for arbitrary measurable tests. -/
theorem integrate (P : Rule n m) (T : ℕ) (ν : Measure (Tape n m))
    (f : Fin (T+1)×Past→ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ ω,f (observed P T ω) ∂ν) =
      ∑ i : Fin (T+1), ∫⁻ ω,(layer P T i).indicator (fun h => f (i,h)) (atStage P ω i) ∂ν := by
  classical
  have mm i : Measurable (fun ω => (layer P T i).indicator (fun h => f (i,h)) (atStage P ω i)) :=
    ((mf.comp (measurable_const.prodMk measurable_id)).indicator (layer_m P T i)).comp (measurable_atStage P i)
  rw [←lintegral_finset_sum _ (fun i _ => mm i)]
  apply lintegral_congr; intro ω
  rw [Finset.sum_eq_single (time P T ω)]
  · simp [Set.indicator,←time_eq,observed]
  · intro j _ ne
    simp [Set.indicator,←time_eq,Ne.symm ne]
  · simp

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.StoppedRecord
