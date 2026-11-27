import MatrixGames.EquilibriumCertificates.ScreenedSampling
import MatrixGames.EquilibriumCertificates.PointwiseConfidenceContinuity

/-! # A deterministic deadline with a separately budgeted fallback experiment -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
variable {n m : ℕ} [NeZero n] [NeZero m]

private noncomputable def fallbackBoard (N k : ℕ) (x : Past) (i : Fin n) (j : Fin m) : ℝ :=
  (∑ u : Fin k, x.2 (N + (slot k (i,j) u : ℕ))) / k

omit [NeZero n] [NeZero m] in
private theorem fallback_measurable (N k : ℕ) : Measurable (fallbackBoard (n:=n) (m:=m) N k) := by
  unfold fallbackBoard
  fun_prop

/-- After the deadline, finish the experiment by sampling each cell a fixed number of times. -/
noncomputable def deadlineSweep (P : Rule n m) (N k : ℕ) : Rule n m where
  cell t := if t<N then P.cell t else fun _ => sweepVisit k (t-N)
  halt t := if t≤N then P.halt t else fun _ => decide (t=N+sweepLength n m k)
  advice t := if t≤N then P.advice t else fun x =>
    (Selector.p (fallbackBoard (n:=n) (m:=m) N k x), Selector.q (fallbackBoard (n:=n) (m:=m) N k x))
  cell_m t := by split <;> first | exact P.cell_m t | exact measurable_const
  halt_m t := by split <;> first | exact P.halt_m t | exact measurable_const
  advice_m t := by
    split
    · exact P.advice_m t
    · exact (Selector.measurable_p.comp (fallback_measurable (n:=n) (m:=m) N k)).prodMk
        (Selector.measurable_q.comp (fallback_measurable (n:=n) (m:=m) N k))

private theorem cap_cell (P : Rule n m) (N k t : ℕ) : (deadlineSweep P N k).cell t =
    if t<N then P.cell t else fun _ => sweepVisit k (t-N) := rfl

private theorem cap_halt (P : Rule n m) (N k t : ℕ) : (deadlineSweep P N k).halt t =
    if t≤N then P.halt t else fun _ => decide (t=N+sweepLength n m k) := rfl

private theorem cap_advice (P : Rule n m) (N k t : ℕ) : (deadlineSweep P N k).advice t =
    if t≤N then P.advice t else fun x =>
      (Selector.p (fallbackBoard (n:=n) (m:=m) N k x),Selector.q (fallbackBoard (n:=n) (m:=m) N k x)) := rfl

private theorem same_stage (P : Rule n m) (N k : ℕ) (ω : Tape n m) (t : ℕ) (ht : t ≤ N) :
    atStage (deadlineSweep P N k) ω t = atStage P ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have p := ih (by omega)
    have hist := congrArg Prod.snd p
    change history (deadlineSweep P N k) ω t = history P ω t at hist
    unfold atStage
    congr 1
    simp only [history,cap_cell,if_pos (by omega : t<N),hist]

theorem deadlineSweep_stops_iff (P : Rule n m) (N k : ℕ) (ω : Tape n m) (t : ℕ) :
    stops (deadlineSweep P N k) t ω ↔
      (t ≤ N ∧ stops P t ω) ∨
      (N < t ∧ t = N + sweepLength n m k) := by
  by_cases e : t ≤ N
  · simp only [stops,same_stage P N k ω t e,cap_halt,e,ite_true,not_lt.mpr e,
      true_and,false_and,or_false]
  · simp only [stops,cap_halt,e,ite_false,lt_of_not_ge e,decide_eq_true_eq,false_and,
      true_and,false_or]

private theorem sweep_pos {k : ℕ} (hk : 0<k) : 0<sweepLength n m k := by
  rw [sweepLength_eq]
  exact Nat.mul_pos (Nat.mul_pos (NeZero.pos n) (NeZero.pos m)) hk

theorem deadlineSweep_preserves_first (P : Rule n m) (N k : ℕ) (ω : Tape n m) {t : ℕ}
    (h : firstStop P t ω) (le : t≤N) : firstStop (deadlineSweep P N k) t ω := by
  refine ⟨(deadlineSweep_stops_iff P N k ω t).2 (.inl ⟨le,h.1⟩),?_⟩
  intro j hj
  rcases (deadlineSweep_stops_iff P N k ω j).1 hj with e|e
  · exact h.2 j e.2
  · exact (Nat.not_lt.mpr (j.isLt.le.trans le)) e.1

private theorem fallback_data (P : Rule n m) (N k : ℕ) (ω : Tape n m) :
    fallbackBoard N k (atStage (deadlineSweep P N k) ω (N + sweepLength n m k)) =
      empiricalBoard (offsetSample N k) ω := by
  ext i j
  apply congrArg (fun z : ℝ => z/k)
  apply Finset.sum_congr rfl
  intro u _
  have lt := Nat.add_lt_add_left (slot k (i,j) u).isLt N
  have nlt := not_lt.mpr (Nat.le_add_right N (slot k (i,j) u : ℕ))
  change history (deadlineSweep P N k) ω (N+sweepLength n m k) (N+(slot k (i,j) u : ℕ)) = _
  rw [history_recorded _ _ lt]
  simp only [cap_cell,if_neg nlt,Nat.add_sub_cancel_left,sweepVisit_slot]
  rfl

/-- Pathwise error spending plus a deterministic completion gives global validity. -/
theorem deadlineSweep_global (P : Rule n m) (N : ℕ) {k : ℕ} (hk : 0<k) {c : ℝ≥0} {ε α β : ℝ}
    (hε : 0<ε) (hα : 0≤α) (hβ : 0<β) (hc : 0<c)
    (safe : ∀ (B : Fin n → Fin m → ℝ) (E : CellLaws B c), law E (error P B ε) ≤ ENNReal.ofReal α)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2) :
    globallyCorrect (deadlineSweep P N k) c ε (α+β) := by
  intro B E
  let T := sweepLength n m k
  have hp : 0<T := sweep_pos hk
  refine ⟨ae_of_all _ (fun ω => ⟨N+T, (deadlineSweep_stops_iff P N k ω _).2 (.inr ⟨by omega,rfl⟩)⟩),?_⟩
  let bad := {ω | ¬Good B ε (Selector.p (empiricalBoard (offsetSample N k) ω))
    (Selector.q (empiricalBoard (offsetSample N k) ω))}
  have prob : law E bad ≤ ENNReal.ofReal β := by
    have H := empirical_solver_confidence hk B (offsetSample N k) hε hβ hc (by simpa using budget)
      (offsetSample_independent E N k) (offsetSample_proxy E N k)
    simpa only [bad,measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal H
  have sub : error (deadlineSweep P N k) B ε ⊆ error P B ε ∪ bad := by
    rintro ω ⟨t,⟨ht,prev⟩,fail⟩
    rcases (deadlineSweep_stops_iff P N k ω t).1 ht with early|late
    · left
      refine ⟨t,⟨early.2,fun j hj => prev j ((deadlineSweep_stops_iff P N k ω j).2 (.inl ⟨
        le_trans (Nat.le_of_lt j.isLt) early.1,hj⟩))⟩,?_⟩
      simpa only [cap_advice,if_pos early.1,same_stage P N k ω t early.1] using fail
    · right
      rw [late.2] at fail
      have ne : ¬N+sweepLength n m k ≤ N := by change ¬N+T≤N; omega
      simpa only [cap_advice,if_neg ne,fallback_data] using fail
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add hα hβ.le]
  exact add_le_add (safe B E) prob


/-- On each trajectory the fallback overhead is a prescribed fraction of the
original query count as soon as its budget is that fraction of the deadline. -/
theorem deadline_count (P : Rule n m) (N : ℕ) {k : ℕ} (hk : 0<k) (q : ℝ≥0∞)
    (budget : (sweepLength n m k : ℝ≥0∞) ≤ q*(N:ℝ≥0∞)) (ω : Tape n m) :
    count (deadlineSweep P N k) ω ≤ (1+q)*min (count P ω) (N:ℝ≥0∞) := by
  classical
  let U := sweepLength n m k
  have hp : 0<U := sweep_pos hk
  by_cases early : ∃ t, t≤N ∧ stops P t ω
  · let t := Nat.find early
    have st := Nat.find_spec early
    have small : t≤N := st.1
    have first : firstStop P t ω :=
      ⟨st.2,fun j hj => Nat.find_min early j.isLt ⟨j.isLt.le.trans small,hj⟩⟩
    rw [count_eq_firstStop _ _ (deadlineSweep_preserves_first P N k ω first small),
      count_eq_firstStop _ _ first,min_eq_left (by exact_mod_cast small),add_mul,one_mul]
    exact le_self_add
  · have first : firstStop (deadlineSweep P N k) (N+U) ω := by
      refine ⟨(deadlineSweep_stops_iff P N k ω _).2 (.inr ⟨by omega,rfl⟩),?_⟩
      intro j hj
      rcases (deadlineSweep_stops_iff P N k ω j).1 hj with e|e
      · exact early ⟨_,e⟩
      · exact (Nat.ne_of_lt j.isLt) e.2
    have base : (N:ℝ≥0∞) ≤ count P ω := by
      unfold count
      apply le_trans _ (ENNReal.sum_le_tsum (Finset.range N))
      have live t (ht : t ∈ Finset.range N) : ∀ j : Fin (t+1), ¬stops P j ω :=
        fun j sj => early ⟨j,by have := Finset.mem_range.mp ht; have := j.isLt; omega,sj⟩
      rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ≥0∞)) (fun t ht => if_pos (live t ht))]
      simp
    rw [count_eq_firstStop _ _ first,min_eq_right base,Nat.cast_add,add_mul,one_mul]
    exact add_le_add_left budget _

theorem deadline_expected (P : Rule n m) (N : ℕ) {k : ℕ} (hk : 0<k) (q : ℝ≥0∞)
    (budget : (sweepLength n m k : ℝ≥0∞) ≤ q*(N:ℝ≥0∞))
    {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) :
    expected (deadlineSweep P N k) E ≤ (1+q)*expected P E := by
  refine (lintegral_mono (fun ω => (deadline_count P N hk q budget ω).trans
    (mul_le_mul_left' (min_le_left _ _) _))).trans_eq ?_
  exact lintegral_const_mul _ (measurable_count P)

/-- In this benchmark every possible tape must stop by a common deterministic
horizon. Both the horizon and the learner may vary in the infimum. -/
noncomputable def boundedPointwise (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ P : {P : Rule n m // globallyCorrect P c ε δ ∧
    ∃ N : ℕ, ∀ ω, ∃ t, t≤N ∧ stops P t ω}, ⨆ E : CellLaws A c, expected P.1 E

theorem bounded_pointwise_approximation (A : Fin n → Fin m → ℝ) {c : ℝ≥0} (hc : 0<c)
    {ε α β q : ℝ} (he : 0<ε) (ha : 0≤α) (hb : 0<β) (hq : 0<q) :
    boundedPointwise A c ε (α+β) ≤ (1+ENNReal.ofReal q)*pointwise A c ε α := by
  let w := 8*(c:ℝ)*Real.log (2*n*m/β)
  obtain ⟨k,kh⟩ := exists_nat_gt (max 0 (w/ε^2))
  have kp : 0<k := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) kh : (0:ℝ)<k)
  have kb : w ≤ (k:ℝ)*ε^2 := (div_le_iff₀ (sq_pos_of_pos he)).mp ((le_max_right _ _).trans kh.le)
  let U := sweepLength n m k
  obtain ⟨N,nh⟩ := exists_nat_ge ((U:ℝ)/q)
  have cost : (U:ℝ≥0∞) ≤ ENNReal.ofReal q*(N:ℝ≥0∞) := by
    have le := (div_le_iff₀ hq).mp nh
    simpa only [mul_comm (N:ℝ),ENNReal.ofReal_mul hq.le,ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal le
  unfold pointwise
  rw [ENNReal.mul_iInf_of_ne (show (1:ℝ≥0∞)+ENNReal.ofReal q≠0 by simp)
    (show (1:ℝ≥0∞)+ENNReal.ofReal q≠⊤ by finiteness)]
  apply le_iInf
  intro P
  let M := deadlineSweep P.1 N k
  have correct : globallyCorrect M c ε (α+β) :=
    deadlineSweep_global _ _ kp he ha hb hc (fun B E => (P.2 B E).2) kb
  have cap : ∀ ω, ∃ t, t≤N+U ∧ stops M t ω := fun ω =>
    ⟨N+U,le_rfl,(deadlineSweep_stops_iff P.1 N k ω _).mpr (.inr ⟨by have : 0<U := sweep_pos kp; omega,rfl⟩)⟩
  refine (iInf_le _ ⟨M,correct,N+U,cap⟩).trans (iSup_le fun E => ?_)
  exact (deadline_expected P.1 N kp _ cost E).trans
    (mul_le_mul_left' (le_iSup (fun F : CellLaws A c => expected P.1 F) E) _)

/-- At every interior confidence, bounded-horizon globally correct rules
have exactly the same infimal cost as arbitrary almost surely stopping rules. -/
theorem bounded_pointwise_eq (A : Fin n → Fin m → ℝ) {c : ℝ≥0} (hc : 0<c)
    {ε δ : ℝ} (he : 0<ε) (hd : 0<δ) (hd' : δ<1) :
    boundedPointwise A c ε δ = pointwise A c ε δ := by
  have low : pointwise A c ε δ ≤ boundedPointwise A c ε δ := by
    unfold pointwise boundedPointwise
    apply le_iInf
    intro P
    exact iInf_le (fun Q : {Q : Rule n m // globallyCorrect Q c ε δ} =>
      ⨆ E : CellLaws A c, expected Q.1 E) ⟨P.1,P.2.1⟩
  apply le_antisymm _ low
  have cont := (pointwise_confidence_convex A hc he).continuousOn isOpen_Ioo
  have atδ := cont.continuousAt (isOpen_Ioo.mem_nhds ⟨hd,hd'⟩)
  have arg : ContinuousAt (fun b : ℝ => δ-b) 0 := by fun_prop
  have rc : ContinuousAt (fun b : ℝ => (1+b)*(pointwise A c ε (δ-b)).toReal) 0 :=
    (by fun_prop : ContinuousAt (fun b : ℝ => 1+b) 0).mul
      (by simpa only [Function.comp_def] using (show ContinuousAt _ ((fun b : ℝ => δ-b) 0) by simpa using atδ).comp arg)
  have lim : Filter.Tendsto (fun b : ℝ => ENNReal.ofReal ((1+b)*(pointwise A c ε (δ-b)).toReal))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (pointwise A c ε δ)) := by
    simpa only [Function.comp_def,add_zero,sub_zero,one_mul,ENNReal.ofReal_toReal
      (pointwise_ne_top_of_confidence A hc he hd hd'.le)] using
      (ENNReal.continuous_ofReal.continuousAt.comp rc).tendsto.mono_left
        (nhdsWithin_le_nhds : nhdsWithin 0 (Set.Ioi (0:ℝ)) ≤ nhds 0)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with b hb hsmall
  change 0<b at hb
  change b<δ at hsmall
  have ap := bounded_pointwise_approximation A hc he (sub_nonneg.mpr hsmall.le) hb hb
  rw [sub_add_cancel,←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one hb.le] at ap
  rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal
    (pointwise_ne_top_of_confidence A hc he (sub_pos.mpr hsmall) (by linarith))]
  exact ap

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
