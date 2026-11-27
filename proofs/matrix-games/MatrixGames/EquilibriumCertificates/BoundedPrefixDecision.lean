import MatrixGames.EquilibriumCertificates.FiniteTableStability
import MatrixGames.EquilibriumCertificates.CellCoverageLowerBounds
import MatrixGames.EquilibriumCertificates.BoundedHorizonApproximation

/-! # Reading a capped adaptive decision from a finite potential table -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal
noncomputable section
variable {n m H : ℕ}
abbrev Prefix (n m H : ℕ) := (Slots n m H→ℝ) × ℝ

def restore (H : ℕ) (v : Prefix n m H) : Tape n m
  | none => v.2
  | some (t,a) => if ht : t<H then v.1 (⟨t,ht⟩,a) else 0

theorem restore_m (H : ℕ) : Measurable (restore (n:=n) (m:=m) H) := by
  refine measurable_pi_lambda _ fun i => ?_
  rcases i with _|⟨t,a⟩
  · exact measurable_snd
  · by_cases ht : t<H
    · simpa [restore,ht] using (measurable_pi_apply ((⟨t,ht⟩,a) : Slots n m H)).comp (measurable_fst (β:=ℝ))
    · simp [restore,ht,measurable_const]

theorem restore_stage (P : Rule n m) (w : Tape n m) (t : ℕ) (early : t≤H) :
    atStage P (restore H (rawPrefix H w)) t=atStage P w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have pre := ih (by omega)
    change appendObservation t (atStage P (restore H (rawPrefix H w)) t)
      (restore H (rawPrefix H w) (some (t,P.cell t (atStage P (restore H (rawPrefix H w)) t)))) =
      appendObservation t (atStage P w t) (w (some (t,P.cell t (atStage P w t))))
    rw [pre]; simp [restore,rawPrefix,show t<H by omega]

theorem restore_first (P : Rule n m) (w : Tape n m) (t : ℕ) (early : t≤H) :
    firstStop P t (restore H (rawPrefix H w)) ↔ firstStop P t w := by
  unfold firstStop stops
  have rec (i : Fin t) := restore_stage P w i (i.isLt.le.trans early)
  simp only [restore_stage P w t early,rec]

def before (P : Rule n m) (H : ℕ) := ∀ w,∃ t,t<H ∧ firstStop P t w
theorem before_of_stops (P : Rule n m) {H : ℕ} (cap : ∀ w,∃ t,t<H ∧ stops P t w) : before P H := by
  classical
  intro w
  have ex := cap w
  let t := Nat.find ex
  have first := Nat.find_spec ex
  exact ⟨t,first.1,first.2,fun j st => Nat.find_min ex j.isLt ⟨j.isLt.trans first.1,st⟩⟩

private theorem first_unique (P : Rule n m) (w : Tape n m) {j t : ℕ} (p : firstStop P j w) (q : firstStop P t w) : j=t := by
  rcases lt_trichotomy j t with h|h|h
  · exact False.elim (q.2 ⟨j,h⟩ p.1)
  · exact h
  · exact False.elim (p.2 ⟨t,h⟩ q.1)

theorem count_restore (P : Rule n m) (cap : before P H) (w : Tape n m) :
    count P (restore H (rawPrefix H w))=count P w := by
  obtain ⟨t,early,st⟩ := cap w
  rw [count_eq_firstStop _ _ ((restore_first P w t early.le).mpr st),count_eq_firstStop _ _ st]

theorem error_restore (P : Rule n m) (cap : before P H) (A : Fin n→Fin m→ℝ) (ε : ℝ) (w : Tape n m) :
    restore H (rawPrefix H w) ∈ error P A ε ↔ w ∈ error P A ε := by
  obtain ⟨t,early,st⟩ := cap w
  have st' := (restore_first P w t early.le).mpr st
  constructor
  · rintro ⟨j,s,bad⟩; rw [first_unique P _ s st',restore_stage P w _ early.le] at bad
    exact ⟨_,st,bad⟩
  · rintro ⟨j,s,bad⟩; rw [first_unique P _ s st] at bad
    exact ⟨_,st',by simpa only [restore_stage P w _ early.le] using bad⟩

theorem count_cap (P : Rule n m) (cap : before P H) (w : Tape n m) : count P w<(H:ℝ≥0∞) := by
  obtain ⟨t,early,st⟩ := cap w
  rw [count_eq_firstStop _ _ st]; exact_mod_cast early

theorem test_event {S : Type*} [MeasurableSpace S] {μ ν : Measure S} {d : ℝ≥0∞}
    (dist : TestBound μ ν d) {U : Set S} (um : MeasurableSet U) : μ U≤ν U+d := by
  simpa [lintegral_indicator um] using dist (U.indicator (fun _ => 1)) (measurable_const.indicator um)
    (fun x => by by_cases ex : x∈U <;> simp [ex])

theorem test_charge {S : Type*} [MeasurableSpace S] {μ ν : Measure S} {d : ℝ≥0∞}
    (dist : TestBound μ ν d) (H : ℕ) (positive : 0<H) {f : S→ℝ≥0∞} (mf : Measurable f)
    (bound : ∀ x,f x≤H) : (∫⁻ x,f x ∂μ)≤(∫⁻ x,f x ∂ν)+H*d := by
  let C := (H:ℝ≥0∞)
  have nz : C≠0 := by dsimp [C]; exact_mod_cast positive.ne'
  have fin : C≠⊤ := ENNReal.natCast_ne_top _
  have mg := mf.div_const C
  have unit (x) : f x / C≤1 := by
    exact (ENNReal.div_le_iff nz fin).mpr (by simpa [C] using bound x)
  have t := mul_le_mul_left' (dist (fun x => f x/C) mg unit) C
  rw [mul_add,←lintegral_const_mul C mg,←lintegral_const_mul C mg] at t
  simpa only [ENNReal.mul_div_cancel nz fin] using t

theorem prefix_comparison (P : Rule n m) {H : ℕ} (cap : before P H) (hp : 0<H)
    {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (E : CellLaws A c) (ε : ℝ) (μ : Measure (Prefix n m H))
    {d : ℝ≥0∞} (dist : TestBound μ ((Measure.pi fun t : Slots n m H => E.marginal t.2).prod seedLaw) d) :
    μ (restore H ⁻¹' error P A ε) ≤ law E (error P A ε)+d ∧
    (∫⁻ v,count P (restore H v) ∂μ) ≤ expected P E+H*d := by
  have mp := rawPrefix_law E H
  have me := (restore_m H) (measurable_error P A ε)
  have eq : rawPrefix H ⁻¹' (restore H ⁻¹' error P A ε)=error P A ε := Set.ext (error_restore P cap A ε)
  have lawEq := mp.measure_preimage me.nullMeasurableSet
  rw [eq] at lawEq
  constructor
  · simpa only [←lawEq] using test_event dist me
  · have mc := (measurable_count P).comp (restore_m H)
    have countEq := mp.lintegral_comp mc
    change (∫⁻ w,count P (restore H (rawPrefix H w)) ∂law E)=_ at countEq
    simp_rw [count_restore P cap] at countEq
    simpa only [←countEq,expected] using test_charge dist H hp mc (fun v => (count_cap P cap (restore H v)).le)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
