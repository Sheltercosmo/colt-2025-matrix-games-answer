import MatrixGames.EquilibriumCertificates.FiniteFeedbackStopping
import MatrixGames.EquilibriumCertificates.AdaptiveObservationLaw
import MatrixGames.EquilibriumCertificates.ShiftedReportRisk

/-! # Statistical validity and cost of a randomized finite query program -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m H : ℕ} {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
variable [NeZero n] [NeZero m]

instance optionSingleton (X : Type*) [MeasurableSpace X] [MeasurableSingletonClass X] :
    MeasurableSingletonClass (Option X) := by
  constructor; intro x
  let e := Equiv.optionEquivSumPUnit.{0} X
  have ms : MeasurableSet ({e x} : Set (X⊕PUnit)) := by
    cases x with
    | none => simpa only [Set.image_singleton] using (measurableSet_singleton PUnit.unit).inr_image (α:=X)
    | some x => simpa only [Set.image_singleton] using (measurableSet_singleton x).inl_image (β:=PUnit)
  have same : {x} = e ⁻¹' ({e x} : Set (X⊕PUnit)) := by ext z; exact e.injective.eq_iff.symm
  rw [same]; exact optionMap_m ms

def directBad (A : Fin n→Fin m→ℝ) (ε : ℝ) : Set (ℕ×Option (Answer n m)) :=
  {s | ∃ x, s.2=some x ∧ ¬Good A ε x.1 x.2}

omit [NeZero n] [NeZero m] in
theorem directBad_m (A : Fin n→Fin m→ℝ) (ε : ℝ) : MeasurableSet (directBad A ε) := by
  let E := {x : Answer n m | ¬Good A ε x.1 x.2}
  have mE : MeasurableSet E := (measurable_pair_valid (B:=fun _ : Answer n m => A) measurable_const measurable_fst measurable_snd ε).compl
  let e := Equiv.optionEquivSumPUnit.{0} (Answer n m)
  have ev : directBad A ε = (fun w : ℕ×Option (Answer n m) => e w.2) ⁻¹' (Sum.inl '' E) := by
    ext ⟨_,(_|⟨p,q⟩)⟩ <;> simp [directBad,E,e]
  rw [ev]
  exact (optionMap_m.comp measurable_snd) mE.inl_image

private theorem independent_fallback (D : Implementation n m H Y Ω) {k : ℕ} (kp : 0<k)
    {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (E : CellLaws A c) {ε β : ℝ} (ep : 0<ε) (bp : 0<β) (cp : 0<c)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2) (u : ℕ) :
    law E ({w | result D w=(u,none)} ∩ {w | ¬Good A ε (trueRescue u k w).1 (trueRescue u k w).2}) ≤
      law E {w | result D w=(u,none)}*ENNReal.ofReal β := by
  let P := learner D k
  let S : Set Past := {h | state D u h=.inl (u,none)}
  have ms : MeasurableSet S := by
    change MeasurableSet (state D u ⁻¹' ({Sum.inl (u,none)} : Set (State n m Y (Answer n m))))
    apply state_m
    simpa only [Set.image_singleton] using
      (measurableSet_singleton (u,(none : Option (Answer n m)))).inl_image (β:=PublicPath n m Y×Cell n m)
  let I := Cell n m × Fin k
  let timeAt (i : I) := u+(slot k i.1 i.2:ℕ)
  let window (w : Tape n m) (i : I) := w (some (timeAt i,i.1))
  let B (v : I→ℝ) (i : Fin n) (j : Fin m) := (∑ s : Fin k,v ((i,j),s))/k
  have mb : Measurable B := by unfold B; fun_prop
  let K := {v : I→ℝ | ¬Good A ε (Selector.p (B v)) (Selector.q (B v))}
  have mk : MeasurableSet K := (measurable_pair_valid measurable_const (Selector.measurable_p.comp mb)
    (Selector.measurable_q.comp mb) ε).compl
  have ind := past_independent_window P E u timeAt (fun i : I => i.1) (fun _ => Nat.le_add_right ..)
  have prod := ind.measure_inter_preimage_eq_mul S K ms mk
  have head : {w | result D w=(u,none)} = (fun w => atStage P w u) ⁻¹' S := by
    ext w; change result D w=(u,none) ↔ state D u (atStage P w u)=.inl (u,none)
    rw [state_on_tape,terminal_iff]; simp
  have tail : {w | ¬Good A ε (trueRescue u k w).1 (trueRescue u k w).2}=window ⁻¹' K := rfl
  have bound : law E (window ⁻¹' K) ≤ ENNReal.ofReal β := by
    have h := empirical_solver_confidence kp A (offsetSample u k) ep bp cp (by simpa using budget)
      (offsetSample_independent E u k) (offsetSample_proxy E u k)
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal h
  rw [head,tail,prod]
  exact mul_le_mul_left' bound _

theorem risk_le (D : Implementation n m H Y Ω) {k : ℕ} (kp : 0<k)
    {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (E : CellLaws A c) {ε β : ℝ} (ep : 0<ε) (bp : 0<β) (cp : 0<c)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2) :
    law E (error (learner D k) A ε) ≤ law E (result D ⁻¹' directBad A ε)+ENNReal.ofReal β := by
  let P := learner D k
  let F (u : Fin (H+1)) := {w | result D w=(u.val,none)}
  let bad (u : Fin (H+1)) := {w | ¬Good A ε (trueRescue u k w).1 (trueRescue u k w).2}
  have mF u : MeasurableSet (F u) := (result_m D) (measurableSet_singleton _)
  have dis : Pairwise (Disjoint on F) := by
    intro i j ne; apply Set.disjoint_left.mpr; intro w h h'
    exact ne (Fin.ext (congrArg Prod.fst ((show result D w=(i.val,none) from h).symm.trans h')))
  have sub : error P A ε ⊆ (result D ⁻¹' directBad A ε) ∪ ⋃ u, F u ∩ bad u := by
    rintro w ⟨t,st,fail⟩
    have start := first_at_charge D k w
    have eq : t=chargedTime (sweepLength n m k) (result D w) := by
      rcases lt_trichotomy t (chargedTime (sweepLength n m k) (result D w)) with less|eq|less
      · exact False.elim (start.2 ⟨_,less⟩ st.1)
      · exact eq
      · exact False.elim (st.2 ⟨_,less⟩ start.1)
    rw [eq] at fail
    have rep := learner_recommendation D k w
    change ¬Good A ε ((learner D k).advice _ _).1 ((learner D k).advice _ _).2 at fail
    rw [rep] at fail
    obtain ⟨u,x,out⟩ : ∃ u x,result D w=(u,x) := ⟨_,_,rfl⟩
    cases x with
    | some x => left; exact ⟨x,congrArg Prod.snd out,by simpa only [out,Option.elim_some,id_eq] using fail⟩
    | none =>
      have cap : trueState D w H=.inl (result D w) := bounded_terminal ..
      rw [out] at cap
      have tl := ((terminal_iff ..).mp cap).2
      right; exact mem_iUnion.mpr ⟨⟨u,by omega⟩,out,by simpa only [out,Option.elim_none] using fail⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
  calc law E (⋃ u, F u ∩ bad u) ≤ ∑ u,law E (F u ∩ bad u) := by simpa only [tsum_fintype] using measure_iUnion_le (μ:=law E) (fun u => F u ∩ bad u)
       _ ≤ ∑ u,law E (F u)*ENNReal.ofReal β := Finset.sum_le_sum fun u _ => independent_fallback D kp E ep bp cp budget u
       _ ≤ _ := by
         have union := measure_iUnion dis mF (μ:=law E)
         rw [tsum_fintype] at union
         rw [←Finset.sum_mul,←union]
         exact (mul_le_mul_right' (prob_le_one) (ENNReal.ofReal β)).trans_eq (one_mul _)

theorem table_cost (D : Implementation n m H Y Ω) (k : ℕ) {A : Fin n→Fin m→ℝ} {c : ℝ≥0}
    (E : CellLaws A c) (ν : Measure Ω)
    (mp : MeasurePreserving (fun w => (bins D w,(D.decode (w none)).2)) (law E)
       ((Measure.pi fun t : Slots n m H => symbolLaw D.encoder E t.2).prod ν)) :
    expected (learner D k) E = ∫⁻ w, (chargedTime (sweepLength n m k) (lastRecord D.program H w.2 w.1) : ℕ)
      ∂((Measure.pi fun t : Slots n m H => symbolLaw D.encoder E t.2).prod ν) := by
  have mtime : Measurable (fun v : ℕ×Option (Answer n m) => chargedTime (sweepLength n m k) v) := by
    let m := optionCases (measurable_snd : Measurable (Prod.snd : (ℕ×Option (Answer n m)) → _))
      (f:=fun x => x.1+sweepLength n m k) (l:=fun x _ => x.1) (measurable_fst.add measurable_const)
      (measurable_fst.comp measurable_fst)
    convert m using 1; funext v; rcases v with ⟨u,(_|x)⟩ <;> simp [chargedTime]
  have bm := (measurable_of_countable (fun t : ℕ => (t:ℝ≥0∞))).comp (mtime.comp (lastRecord_m D.program H))
  unfold expected; simp_rw [learner_count]
  exact mp.lintegral_comp bm

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
