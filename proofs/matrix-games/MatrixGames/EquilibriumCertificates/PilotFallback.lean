import MatrixGames.EquilibriumCertificates.CappedSampling

/-! # Testing a recommendation once before a fresh fallback

A test on the common pilot can be shared by any number of contrasts. Its
pointwise cost pays the full fixed pilot length and charges the fallback
only on rejection. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ}

/-- This partial rule makes at most one recommendation, at epoch M. -/
def fixedPilot (M : ℕ) (visit : ℕ → Cell n m) (x : Answer n m) (pass : Set Past) (hp : MeasurableSet pass) :
    Rule n m := by
  classical
  exact {
    cell := fun t _ => visit t
    halt := fun t h => if t=M then decide (h∈pass) else false
    advice := fun _ _ => x
    cell_m := fun _ => measurable_const
    halt_m := fun t => by
      by_cases e : t=M
      · simp only [e,ite_true]
        apply measurable_to_countable'
        intro y
        cases y <;> simp only [Set.preimage,Set.mem_singleton_iff,decide_eq_false_iff_not,decide_eq_true_eq]
        · exact hp.compl
        · exact hp
      · simpa only [if_neg e] using (measurable_const (a:=false) : Measurable (fun _ : Past => false))
    advice_m := fun _ => measurable_const }

def pilotPass (M : ℕ) (visit : ℕ → Cell n m) (x : Answer n m) (pass : Set Past) (hp : MeasurableSet pass) :
    Set (Tape n m) := (fun ω => atStage (fixedPilot M visit x pass hp) ω M) ⁻¹' pass

theorem pilot_stops (M : ℕ) (visit : ℕ → Cell n m) (x : Answer n m) (pass : Set Past) (hp : MeasurableSet pass)
    (ω : Tape n m) (t : ℕ) :
    stops (fixedPilot M visit x pass hp) t ω ↔ t=M ∧ ω∈pilotPass M visit x pass hp := by
  classical
  by_cases e : t=M
  · subst t; simp [stops,fixedPilot,pilotPass]
  · simp [stops,fixedPilot,e]

theorem pilot_sample (M : ℕ) (visit : ℕ → Cell n m) (x : Answer n m) (pass : Set Past) (hp : MeasurableSet pass)
    (ω : Tape n m) (t : Fin M) : (atStage (fixedPilot M visit x pass hp) ω M).2 t = ω (some (t,visit t)) :=
  history_recorded (fixedPilot M visit x pass hp) ω t.isLt

variable [NeZero n] [NeZero m]

theorem pointwise_le_pilot {A : Fin n → Fin m → ℝ} {c : ℝ≥0} {ε α β : ℝ}
    (he : 0<ε) (hc : 0<c) (hα : 0≤α) (hβ : 0<β) (M : ℕ) (visit : ℕ → Cell n m) (x : Answer n m)
    (pass : Set Past) (hp : MeasurableSet pass) (k : ℕ) (hk : 0<k) (hm : M≤sweepLength n m k)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2)
    (safe : ∀ (B : Fin n → Fin m → ℝ) (E : CellLaws B c), ¬ Good B ε x.1 x.2 →
      law E (pilotPass M visit x pass hp) ≤ ENNReal.ofReal α)
    {ρ : ℝ≥0∞} (rej : ∀ E : CellLaws A c, law E (pilotPass M visit x pass hp)ᶜ ≤ ρ) :
    pointwise A c ε (α+β) ≤ (M:ℝ≥0∞) + 2*(sweepLength n m k:ℝ≥0∞)*ρ := by
  classical
  let P := fixedPilot M visit x pass hp
  let S := pilotPass M visit x pass hp
  have safe' (B : Fin n → Fin m → ℝ) (E : CellLaws B c) : law E (error P B ε) ≤ ENNReal.ofReal α := by
    by_cases ok : Good B ε x.1 x.2
    · have eq : error P B ε = ∅ := Set.eq_empty_of_forall_not_mem fun ω ⟨t,_,bad⟩ => bad ok
      simp [eq]
    · refine (measure_mono ?_).trans (safe B E ok)
      rintro ω ⟨t,st,_⟩
      exact ((pilot_stops M visit x pass hp ω t).1 st.1).2
  apply pointwise_le (cappedSweep_global P hk he hα hβ hc safe' budget)
  intro E
  have ms : MeasurableSet S := (measurable_atStage P M) hp
  let T : ℝ≥0∞ := (sweepLength n m k : ℕ)
  have b (ω : Tape n m) : count (cappedSweep P k) ω ≤ (M:ℝ≥0∞)+Sᶜ.indicator (fun _ => 2*T) ω := by
    by_cases e : ω∈S
    · have st : firstStop P M ω := ⟨(pilot_stops M visit x pass hp ω M).2 ⟨rfl,e⟩,
        fun u hu => (Nat.ne_of_lt u.isLt) ((pilot_stops M visit x pass hp ω u).1 hu).1⟩
      rw [count_eq_firstStop _ _ (cappedSweep_preserves_first P k ω st hm),Set.indicator_of_not_mem
        (show ω∉Sᶜ from fun h => h e),add_zero]
    · rw [Set.indicator_of_mem (show ω∈Sᶜ from e)]
      exact ((cappedSweep_count P hk ω).trans (mul_le_mul_left' (min_le_right _ _) 2)).trans le_add_self
  apply (lintegral_mono b).trans
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_indicator ms.compl,
    lintegral_const,Measure.restrict_apply_univ]
  exact add_le_add_left (mul_le_mul_left' (rej E) _) _

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
