import MatrixGames.EquilibriumCertificates.ScreenedSampling

/-! # Completing a partial certificate rule with a bounded fresh sweep

The original rule is allowed to run forever on alternative matrices. This wrapper
preserves every early answer, uses a fixed fresh sample on timeout, and controls
the expected cost on any specified matrix. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
variable {n m : ℕ} [NeZero n] [NeZero m]

private noncomputable def fallbackBoard (k : ℕ) (x : Past) (i : Fin n) (j : Fin m) : ℝ :=
  (∑ u : Fin k, x.2 (sweepLength n m k + (slot k (i,j) u : ℕ))) / k

omit [NeZero n] [NeZero m] in
private theorem fallback_measurable (k : ℕ) : Measurable (fallbackBoard (n:=n) (m:=m) k) := by
  unfold fallbackBoard
  fun_prop

/-- Run the initial rule through a cap of one sweep length. If it has not
halted then, spend one further sweep length and return the empirical saddle. -/
noncomputable def cappedSweep (P : Rule n m) (k : ℕ) : Rule n m where
  cell t := if t<sweepLength n m k then P.cell t else fun _ => sweepVisit k (t-sweepLength n m k)
  halt t := if t≤sweepLength n m k then P.halt t else fun _ => decide (t=sweepLength n m k+sweepLength n m k)
  advice t := if t≤sweepLength n m k then P.advice t else fun x =>
    (Selector.p (fallbackBoard (n:=n) (m:=m) k x), Selector.q (fallbackBoard (n:=n) (m:=m) k x))
  cell_m t := by split <;> first | exact P.cell_m t | exact measurable_const
  halt_m t := by split <;> first | exact P.halt_m t | exact measurable_const
  advice_m t := by
    split
    · exact P.advice_m t
    · exact (Selector.measurable_p.comp (fallback_measurable (n:=n) (m:=m) k)).prodMk
        (Selector.measurable_q.comp (fallback_measurable (n:=n) (m:=m) k))

private theorem cap_cell (P : Rule n m) (k t : ℕ) : (cappedSweep P k).cell t =
    if t<sweepLength n m k then P.cell t else fun _ => sweepVisit k (t-sweepLength n m k) := rfl

private theorem cap_halt (P : Rule n m) (k t : ℕ) : (cappedSweep P k).halt t =
    if t≤sweepLength n m k then P.halt t else fun _ => decide (t=sweepLength n m k+sweepLength n m k) := rfl

private theorem cap_advice (P : Rule n m) (k t : ℕ) : (cappedSweep P k).advice t =
    if t≤sweepLength n m k then P.advice t else fun x =>
      (Selector.p (fallbackBoard (n:=n) (m:=m) k x),Selector.q (fallbackBoard (n:=n) (m:=m) k x)) := rfl

private theorem same_stage (P : Rule n m) (k : ℕ) (ω : Tape n m) (t : ℕ) (ht : t ≤ sweepLength n m k) :
    atStage (cappedSweep P k) ω t = atStage P ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have p := ih (by omega)
    have hist := congrArg Prod.snd p
    change history (cappedSweep P k) ω t = history P ω t at hist
    unfold atStage
    congr 1
    simp only [history,cap_cell,if_pos (by omega : t<sweepLength n m k),hist]

theorem cappedSweep_stops_iff (P : Rule n m) (k : ℕ) (ω : Tape n m) (t : ℕ) :
    stops (cappedSweep P k) t ω ↔
      (t ≤ sweepLength n m k ∧ stops P t ω) ∨
      (sweepLength n m k < t ∧ t = sweepLength n m k + sweepLength n m k) := by
  by_cases e : t ≤ sweepLength n m k
  · simp only [stops,same_stage P k ω t e,cap_halt,e,ite_true,not_lt.mpr e,
      true_and,false_and,or_false]
  · simp only [stops,cap_halt,e,ite_false,lt_of_not_ge e,decide_eq_true_eq,false_and,
      true_and,false_or]

private theorem sweep_pos {k : ℕ} (hk : 0<k) : 0<sweepLength n m k := by
  rw [sweepLength_eq]
  exact Nat.mul_pos (Nat.mul_pos (NeZero.pos n) (NeZero.pos m)) hk

theorem cappedSweep_preserves_first (P : Rule n m) (k : ℕ) (ω : Tape n m) {t : ℕ}
    (h : firstStop P t ω) (le : t≤sweepLength n m k) : firstStop (cappedSweep P k) t ω := by
  refine ⟨(cappedSweep_stops_iff P k ω t).2 (.inl ⟨le,h.1⟩),?_⟩
  intro j hj
  rcases (cappedSweep_stops_iff P k ω j).1 hj with e|e
  · exact h.2 j e.2
  · exact (Nat.not_lt.mpr (j.isLt.le.trans le)) e.1

private theorem fallback_data (P : Rule n m) (k : ℕ) (ω : Tape n m) :
    fallbackBoard k (atStage (cappedSweep P k) ω (sweepLength n m k + sweepLength n m k)) =
      empiricalBoard (offsetSample (sweepLength n m k) k) ω := by
  ext i j
  apply congrArg (fun z : ℝ => z/k)
  apply Finset.sum_congr rfl
  intro u _
  let T := sweepLength n m k
  have lt := Nat.add_lt_add_left (slot k (i,j) u).isLt T
  have nlt := not_lt.mpr (Nat.le_add_right T (slot k (i,j) u : ℕ))
  change history (cappedSweep P k) ω (T+T) (T+(slot k (i,j) u : ℕ)) = _
  rw [history_recorded _ _ lt]
  dsimp only [T] at *
  simp only [cap_cell,if_neg nlt,Nat.add_sub_cancel_left,sweepVisit_slot]
  rfl

/-- Every trajectory costs no more than twice its original count, truncated
at the cap. This holds pointwise, including nonterminating original runs. -/
theorem cappedSweep_count (P : Rule n m) {k : ℕ} (hk : 0<k) (ω : Tape n m) :
    count (cappedSweep P k) ω ≤ 2 * min (count P ω) (sweepLength n m k : ℝ≥0∞) := by
  classical
  let T := sweepLength n m k
  have hp : 0<T := sweep_pos hk
  by_cases early : ∃ t, t≤T ∧ stops P t ω
  · let t := Nat.find early
    have st := Nat.find_spec early
    have small : t≤T := st.1
    have first : firstStop P t ω :=
      ⟨st.2,fun j hj => Nat.find_min early j.isLt ⟨j.isLt.le.trans small,hj⟩⟩
    have wf : firstStop (cappedSweep P k) t ω := by
      refine ⟨(cappedSweep_stops_iff P k ω t).2 (.inl ⟨small,first.1⟩),?_⟩
      intro j hj
      rcases (cappedSweep_stops_iff P k ω j).1 hj with e|e
      · exact first.2 j e.2
      · change T < (j:ℕ) ∧ _ at e
        have := j.isLt
        omega
    rw [count_eq_firstStop _ _ wf,count_eq_firstStop _ _ first,min_eq_left (by exact_mod_cast small),two_mul]
    exact le_self_add
  · have wf : firstStop (cappedSweep P k) (T+T) ω := by
      refine ⟨(cappedSweep_stops_iff P k ω _).2 (.inr ⟨by change T<T+T; omega,rfl⟩),?_⟩
      intro j hj
      rcases (cappedSweep_stops_iff P k ω j).1 hj with e|e
      · exact early ⟨_,e⟩
      · exact (Nat.ne_of_lt j.isLt) e.2
    have base : (T:ℝ≥0∞) ≤ count P ω := by
      unfold count
      refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range T))
      calc
        _ = ∑ _t ∈ Finset.range T, (1:ℝ≥0∞) := by simp
        _ ≤ _ := Finset.sum_le_sum fun t ht => by
          have ha : ∀ j : Fin (t+1), ¬stops P j ω := fun j sj => early ⟨j,by
            have := Finset.mem_range.mp ht; have := j.isLt; omega,sj⟩
          rw [if_pos ha]
    rw [count_eq_firstStop _ _ wf,min_eq_right base,Nat.cast_add,two_mul]

/-- Pathwise error spending plus a deterministic completion gives global validity. -/
theorem cappedSweep_correct_at (P : Rule n m) {k : ℕ} (hk : 0<k) {c : ℝ≥0} {ε α β : ℝ}
    (hε : 0<ε) (hα : 0≤α) (hβ : 0<β) (hc : 0<c)
    {B : Fin n → Fin m → ℝ} (E : CellLaws B c)
    (safe : law E (error P B ε) ≤ ENNReal.ofReal α)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2) :
    (∀ᵐ ω ∂law E, ∃ t, stops (cappedSweep P k) t ω) ∧
    law E (error (cappedSweep P k) B ε) ≤ ENNReal.ofReal (α+β) := by
  let T := sweepLength n m k
  have hp : 0<T := sweep_pos hk
  refine ⟨ae_of_all _ (fun ω => ⟨T+T, (cappedSweep_stops_iff P k ω _).2 (.inr ⟨by change T<T+T; omega,rfl⟩)⟩),?_⟩
  let bad := {ω | ¬Good B ε (Selector.p (empiricalBoard (offsetSample T k) ω))
    (Selector.q (empiricalBoard (offsetSample T k) ω))}
  have prob : law E bad ≤ ENNReal.ofReal β := by
    have H := empirical_solver_confidence hk B (offsetSample T k) hε hβ hc (by simpa using budget)
      (offsetSample_independent E T k) (offsetSample_proxy E T k)
    simpa only [bad,measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal H
  have sub : error (cappedSweep P k) B ε ⊆ error P B ε ∪ bad := by
    rintro ω ⟨t,⟨ht,prev⟩,fail⟩
    rcases (cappedSweep_stops_iff P k ω t).1 ht with early|late
    · left
      refine ⟨t,⟨early.2,fun j hj => prev j ((cappedSweep_stops_iff P k ω j).2 (.inl ⟨
        le_trans (Nat.le_of_lt j.isLt) early.1,hj⟩))⟩,?_⟩
      simpa only [cap_advice,if_pos early.1,same_stage P k ω t early.1] using fail
    · right
      rw [late.2] at fail
      have ne : ¬sweepLength n m k+sweepLength n m k ≤ sweepLength n m k := by change ¬T+T≤T; omega
      simpa only [cap_advice,if_neg ne,fallback_data] using fail
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add hα hβ.le]
  exact add_le_add safe prob

theorem cappedSweep_global (P : Rule n m) {k : ℕ} (hk : 0<k) {c : ℝ≥0} {ε α β : ℝ}
    (hε : 0<ε) (hα : 0≤α) (hβ : 0<β) (hc : 0<c)
    (safe : ∀ (B : Fin n → Fin m → ℝ) (E : CellLaws B c), law E (error P B ε) ≤ ENNReal.ofReal α)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2) :
    globallyCorrect (cappedSweep P k) c ε (α+β) := by
  intro B E
  exact cappedSweep_correct_at P hk hε hα hβ hc E (safe B E) budget

theorem cappedSweep_expected (P : Rule n m) {k : ℕ} (hk : 0<k) {A : Fin n → Fin m → ℝ}
    {c : ℝ≥0} (E : CellLaws A c) :
    expected (cappedSweep P k) E ≤ 2 * min (expected P E) (sweepLength n m k : ℝ≥0∞) := by
  rw [mul_min]
  apply le_min
  · apply (lintegral_mono (fun ω => (cappedSweep_count P hk ω).trans
      (mul_le_mul_left' (min_le_left _ _) 2))).trans
    rw [lintegral_const_mul _ (measurable_count P)]
    rfl
  · apply (lintegral_mono (fun ω => (cappedSweep_count P hk ω).trans
      (mul_le_mul_left' (min_le_right _ _) 2))).trans
    simp

theorem pointwise_le_cappedSweep (P : Rule n m) {k : ℕ} (hk : 0<k) {A : Fin n → Fin m → ℝ}
    {c : ℝ≥0} {ε α β : ℝ} (hε : 0<ε) (hα : 0≤α) (hβ : 0<β) (hc : 0<c)
    (safe : ∀ (B : Fin n → Fin m → ℝ) (E : CellLaws B c), law E (error P B ε) ≤ ENNReal.ofReal α)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2)
    {b : ℝ≥0∞} (cost : ∀ E : CellLaws A c, expected P E ≤ b) :
    pointwise A c ε (α+β) ≤ 2 * min b (sweepLength n m k : ℝ≥0∞) := by
  apply pointwise_le (cappedSweep_global P hk hε hα hβ hc safe budget)
  intro E
  exact (cappedSweep_expected P hk E).trans (mul_le_mul_left' (min_le_min_right _ (cost E)) 2)

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
