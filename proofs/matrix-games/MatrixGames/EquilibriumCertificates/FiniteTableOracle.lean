import MatrixGames.EquilibriumCertificates.FiniteTableEvaluation
import MatrixGames.EquilibriumCertificates.FiniteFeedbackRisk

/-! Exact finite-table charge and certified direct-error control on the original oracle tape. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Finset Behavioral ReportLottery
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] {n m N H : ℕ}

theorem failed_probe (A : Fin n→Fin m→ℝ) (ε : ℝ) (v : ℕ×Option (Report n m)) :
    test (.failure A) ε v.1 v.2 ↔ v∈directBad A ε := by
  rcases v with ⟨t,(_|⟨p,q⟩)⟩ <;> simp [test,directBad,errors]

theorem charged_cast (U : ℕ) (s : ℕ×Option (Report n m)) :
    charged U s = ((chargedTime U s:ℕ):ℝ) := by
  rcases s with ⟨t,(_|x)⟩ <;> simp [charged,chargedTime]

theorem charge_lintegral (P : Program n m Y Ω (Report n m)) (H : ℕ)
    (ρ : Measure (BinTable n m H Y×Ω)) [IsFiniteMeasure ρ] (U : ℕ) :
    ENNReal.ofReal (∫ w,charged U (lastRecord P H w.2 w.1) ∂ρ) =
       ∫⁻ w,(chargedTime U (lastRecord P H w.2 w.1):ℕ) ∂ρ := by
  rw [ofReal_integral_eq_lintegral_ofReal (charged_integrable P H ρ U) (by
    apply Filter.Eventually.of_forall; intro w; change 0≤charged U (lastRecord P H w.2 w.1)
    rw [charged_cast]; positivity)]
  simp only [charged_cast,ENNReal.ofReal_natCast]

variable [Fintype Y] [MeasurableSingletonClass Y]

theorem execute_cost_ennreal (hN : 0<N) (T : Public (Cell n m) Y n m N H)
    (ν : Slots n m H → Measure (Option Y)) [∀ i,IsProbabilityMeasure (ν i)] (ε : ℝ) (U : ℕ) :
    ENNReal.ofReal (observableCost T ν ε U) = ∫⁻ w,(chargedTime U (lastRecord (execute hN T) H w.2 w.1):ℕ)
      ∂(Measure.pi ν).prod (seedsLaw H) := by
  rw [(finite_table_reverse hN T ν ε).2,charge_lintegral]

theorem execute_risk_ennreal (hN : 0<N) (T : Public (Cell n m) Y n m N H)
    (ν : Slots n m H → Measure (Option Y)) [∀ i,IsProbabilityMeasure (ν i)] (A : Fin n→Fin m→ℝ) (ε : ℝ) :
    ENNReal.ofReal (observableRisk T ν (.failure A) ε) =
      ((Measure.pi ν).prod (seedsLaw H)) ((fun w => lastRecord (execute hN T) H w.2 w.1) ⁻¹' directBad A ε) := by
  rw [(finite_table_reverse hN T ν ε).1,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1; ext w; exact failed_probe A ε _

/-- One rule, independent of all unknown cell distributions, implements the table.
An independent sweep on deferral costs its exact query budget and adds at most β to error. -/
def tabulator (hN : 0<N) (T : Public (Cell n m) Y n m N H) (encoder : RandomizedEncoder n m (Option Y)) :
    Implementation n m H Y (seeds H) :=
  let κ := encoder_on_original_tape encoder H (seedsLaw H)
  ⟨encoder,κ.choose,κ.choose_spec.1,execute hN T⟩

def tableRule [NeZero n] [NeZero m] (hN : 0<N) (T : Public (Cell n m) Y n m N H)
    (encoder : RandomizedEncoder n m (Option Y)) (k : ℕ) : Rule n m := learner (tabulator hN T encoder) k

theorem tableRule_spec [NeZero n] [NeZero m] (hN : 0<N) (T : Public (Cell n m) Y n m N H)
    (encoder : RandomizedEncoder n m (Option Y)) (k : ℕ) (kp : 0<k) :
    let P := tableRule hN T encoder k
    (∀ w,∃ t, t≤H+sweepLength n m k ∧ firstStop P t w) ∧
      ∀ (A : Fin n→Fin m→ℝ) (c : ℝ≥0) (E : CellLaws A c) (ε : ℝ),
       (expected P E=ENNReal.ofReal (observableCost T (fun t : Slots n m H => symbolLaw encoder E t.2) ε (sweepLength n m k))) ∧
       ∀ (β : ℝ), 0<ε → 0<β → 0<c → 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2 →
         law E (error P A ε) ≤ ENNReal.ofReal (observableRisk T (fun t : Slots n m H => symbolLaw encoder E t.2) (.failure A) ε)+ENNReal.ofReal β := by
  let D := tabulator hN T encoder
  have bounded (w : Tape n m) : chargedTime (sweepLength n m k) (result D w)≤H+sweepLength n m k := by
    have tm := (terminal_time D.program H _ _ H (u:=(result D w).1) (x:=(result D w).2) (bounded_terminal D.program H _ (bins D w))).1
    unfold chargedTime; split <;> omega
  refine ⟨fun w => ⟨_,bounded w,first_at_charge D k w⟩,?_⟩
  intro A c E ε
  let ν (t : Slots n m H) := symbolLaw encoder E t.2
  letI (t : Slots n m H) : IsProbabilityMeasure (ν t) := by dsimp [ν]; infer_instance
  have mp : MeasurePreserving (fun w => (bins D w,(D.decode (w none)).2)) (law E)
      ((Measure.pi ν).prod (seedsLaw H)) := (encoder_on_original_tape encoder H (seedsLaw H)).choose_spec.2 A c E
  constructor
  · exact (table_cost D k E _ mp).trans (execute_cost_ennreal hN T ν ε _).symm
  · intro β ep bp cp threshold
    have transfer := mp.measure_preimage ((lastRecord_m D.program H) (directBad_m A ε)).nullMeasurableSet
    have eq : law E (FiniteChannel.result D ⁻¹' directBad A ε) = ENNReal.ofReal (observableRisk T ν (.failure A) ε) :=
      transfer.trans (execute_risk_ennreal hN T ν A ε).symm
    rw [←eq]
    exact risk_le D kp E ep bp cp threshold

theorem oracle_implementation_bounded [NeZero n] [NeZero m] (hN : 0<N) (T : Public (Cell n m) Y n m N H)
    (encoder : RandomizedEncoder n m (Option Y)) (k : ℕ) (kp : 0<k) :
    ∃ P : Rule n m, (∀ w,∃ t, t≤H+sweepLength n m k ∧ firstStop P t w) ∧
      ∀ (A : Fin n→Fin m→ℝ) (c : ℝ≥0) (E : CellLaws A c) (ε : ℝ),
       (expected P E=ENNReal.ofReal (observableCost T (fun t : Slots n m H => symbolLaw encoder E t.2) ε (sweepLength n m k))) ∧
       ∀ (β : ℝ), 0<ε → 0<β → 0<c → 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2 →
         law E (error P A ε) ≤ ENNReal.ofReal (observableRisk T (fun t : Slots n m H => symbolLaw encoder E t.2) (.failure A) ε)+ENNReal.ofReal β :=
  ⟨tableRule hN T encoder k,tableRule_spec hN T encoder k kp⟩

theorem oracle_implementation [NeZero n] [NeZero m] (hN : 0<N) (T : Public (Cell n m) Y n m N H)
    (encoder : RandomizedEncoder n m (Option Y)) (k : ℕ) (kp : 0<k) :
    ∃ P : Rule n m, (∀ w,∃ t, firstStop P t w) ∧
      ∀ (A : Fin n→Fin m→ℝ) (c : ℝ≥0) (E : CellLaws A c) (ε : ℝ),
       (expected P E=ENNReal.ofReal (observableCost T (fun t : Slots n m H => symbolLaw encoder E t.2) ε (sweepLength n m k))) ∧
       ∀ (β : ℝ), 0<ε → 0<β → 0<c → 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2 →
         law E (error P A ε) ≤ ENNReal.ofReal (observableRisk T (fun t : Slots n m H => symbolLaw encoder E t.2) (.failure A) ε)+ENNReal.ofReal β := by
  obtain ⟨P,st,h⟩ := oracle_implementation_bounded hN T encoder k kp
  exact ⟨P,fun w => by obtain ⟨t,_,ht⟩ := st w; exact ⟨t,ht⟩,h⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
