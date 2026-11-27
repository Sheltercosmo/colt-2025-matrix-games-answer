import MatrixGames.EquilibriumCertificates.SharedValidationSweep
import MatrixGames.EquilibriumCertificates.PilotFallback

/-! # A validated empirical saddle point for diffuse strategies

The rule computes a saddle point from one sweep and checks its duality
gap using a separate sweep. A deterministic final sweep is charged only
when the test rejects. No distributional prior is used by the rule.
-/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Holdout
open MeasureTheory ProbabilityTheory Set Real Finset BlockContrast
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n : ℕ} [NeZero n]

abbrev length (n k : ℕ) := sweepLength n n k

def report (k : ℕ) (h : Past) : Answer n n :=
  (Selector.p (boardFromPast (n:=n) (m:=n) k h),Selector.q (boardFromPast (n:=n) (m:=n) k h))

omit [NeZero n] in
theorem report_m (k : ℕ) : Measurable (report (n:=n) k) := by
  have m : Measurable (boardFromPast (n:=n) (m:=n) k) := by unfold boardFromPast; fun_prop
  exact (Selector.measurable_p.comp m).prodMk (Selector.measurable_q.comp m)

def diffuse (x : Answer n n) : Prop := (∑ i,(x.1 i)^2) ≤ 8/n ∧ (∑ j,(x.2 j)^2) ≤ 8/n

omit [NeZero n] in
theorem diffuse_m : MeasurableSet {x : Answer n n | diffuse x} := by
  unfold diffuse
  have p : Measurable (fun x : Answer n n => ∑ i,(x.1 i)^2) := by fun_prop
  have q : Measurable (fun x : Answer n n => ∑ i,(x.2 i)^2) := by fun_prop
  exact (measurableSet_le p measurable_const).inter (measurableSet_le q measurable_const)

def weights (k : ℕ) (a : Cell n n) (h : Past) (b : Cell n n) : ℝ := by
  classical
  exact if diffuse (report (n:=n) k h) then gapWeights (report (n:=n) k h) a.1 a.2 b else 0

omit [NeZero n] in
theorem weights_m (k : ℕ) (a : Cell n n) : Measurable (weights k a) := by
  classical
  apply measurable_pi_lambda
  intro b
  unfold weights
  apply Measurable.ite (diffuse_m.preimage (report_m (n:=n) k))
  · unfold gapWeights
    by_cases r : b.1=a.1 <;> by_cases c : b.2=a.2 <;> simp only [r,c,if_true,if_false] <;>
      apply Measurable.sub <;> first | exact (report_m (n:=n) k).snd.eval | exact (report_m (n:=n) k).fst.eval | exact measurable_const
  · exact measurable_const

def gapBatch (k : ℕ) (a : Cell n n) := batch k (weights k a) (weights_m k a)

def accepted (k : ℕ) (ε : ℝ) : Set Past :=
  {h | diffuse (report (n:=n) k (pastPrefix (length n k) h)) ∧
    ∀ a : Cell n n, (gapBatch k a).readout (length n k) h ≤ ε/2}

omit [NeZero n] in
theorem accepted_m (k : ℕ) (ε : ℝ) : MeasurableSet (accepted (n:=n) k ε) := by
  unfold accepted
  simp only [Set.setOf_and,Set.setOf_forall]
  exact (diffuse_m.preimage ((report_m (n:=n) k).comp (measurable_pastPrefix _))).inter
    (.iInter fun a => measurableSet_le ((gapBatch k a).measurable_readout _) measurable_const)

def visits (k t : ℕ) : Cell n n :=
  if t<length n k then sweepVisit k t else sweepVisit k (t-length n k)

def test (k : ℕ) (ε : ℝ) : Rule n n :=
  { fixedPilot (length n k+length n k) (visits (n:=n) k) default (accepted (n:=n) k ε) (accepted_m (n:=n) k ε) with
    advice := fun _ h => report (n:=n) k (pastPrefix (length n k) h)
    advice_m := fun _ => (report_m (n:=n) k).comp (measurable_pastPrefix _) }

private theorem test_halt (k : ℕ) (ε : ℝ) (ω : Tape n n) (t : ℕ) :
    stops (test (n:=n) k ε) t ω ↔ t=length n k+length n k ∧ atStage (test (n:=n) k ε) ω t∈accepted (n:=n) k ε := by
  classical
  unfold stops
  change (if _ then decide _ else false)=true ↔ _
  by_cases e : t=length n k+length n k <;> simp [e]

theorem first_board (k : ℕ) (ε : ℝ) (ω : Tape n n) :
    boardFromPast k (atStage (test (n:=n) k ε) ω (length n k)) =
      empiricalBoard (offsetSample 0 k) ω := by
  ext i j
  unfold boardFromPast empiricalBoard offsetSample
  congr 1
  apply sum_congr rfl
  intro u _
  rw [show (atStage (test (n:=n) k ε) ω (length n k)).2 (slot k (i,j) u) =
    ω (some ((slot k (i,j) u).val,(test (n:=n) k ε).cell _ _)) from history_recorded _ _ (slot k (i,j) u).isLt]
  change ω (some ((slot k (i,j) u).val,visits k (slot k (i,j) u))) = ω (some (0+(slot k (i,j) u).val,(i,j)))
  rw [visits,if_pos (slot k (i,j) u).isLt,show sweepVisit k (slot k (i,j) u) = (i,j) from sweepVisit_slot k (i,j) u,zero_add]

private theorem visit_holdout (k : ℕ) (ε : ℝ) (i : Fin (length n k)) (h : Past) :
    (test (n:=n) k ε).cell (length n k+i.val) h = cellAt k i := by
  change visits (n:=n) k (length n k+i.val) = _
  rw [visits,if_neg (by omega),Nat.add_sub_cancel_left]
  change (if h : i.val<length n k then ((Fintype.equivFin _).symm ⟨i.val,h⟩).1 else _) = _
  rw [dif_pos i.isLt]
  rfl

def variability (k : ℕ) (c : ℝ≥0) : ℝ≥0 := 32*c/n/k

def risk (n k : ℕ) (c : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  (n:ℝ≥0∞)*n * ENNReal.ofReal (2*exp (-(ε/4)^2/(2*(32*(c:ℝ)/n/k))))

omit [NeZero n] in
private theorem weights_bound (k : ℕ) (a : Cell n n) (h : Past) :
    (∑ b,sqNN (weights k a h b):ℝ≥0) ≤ 32/n := by
  classical
  change ((∑ b,sqNN (weights k a h b):ℝ≥0):ℝ) ≤ _
  push_cast
  by_cases hh : diffuse (report (n:=n) k h)
  · simp only [weights,if_pos hh,sqNN]
    have q := gap_norm (report (n:=n) k h) a.1 a.2
    obtain ⟨row,col⟩ := hh
    change (∑ b,(gapWeights (report (n:=n) k h) a.1 a.2 b)^2) ≤ (32:ℝ)/n
    refine q.trans ((mul_le_mul_of_nonneg_left (add_le_add row col) (by norm_num : (0:ℝ)≤2)).trans_eq ?_)
    ring
  · simp [weights,hh,sqNN]; positivity

private theorem holdout_errors (k : ℕ) (hk : 0<k) (ε : ℝ) (he : 0<ε)
    {A : Fin n→Fin n→ℝ} {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c) :
    let P := test (n:=n) k ε
    let H := length n k
    law E {ω | ∃ a, ε/4 < |(gapBatch k a).readout H (atStage P ω (H+H)) -
      ∑ b,weights k a (atStage P ω H) b*A b.1 b.2|} ≤ risk n k c ε := by
  have np : 0<n := NeZero.pos n
  let v : ℝ≥0 := 32*c/n/k
  have vp : 0<v := by dsimp [v]; positivity
  have bd (a : Cell n n) (h : Past) : (∑ b,sqNN (weights k a h b))*c/k≤v := by
    have z := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (weights_bound k a h) (zero_le c)) (zero_le (k:ℝ≥0))
    exact z.trans_eq (by dsimp [v]; simp only [div_eq_mul_inv]; ac_rfl)
  have prob := family_tail (test (n:=n) k ε) (length n k) hk (visit_holdout k ε) E vp (weights k) (weights_m k) bd (by linarith : 0<ε/4)
  simpa [v,risk,Cell,gapBatch] using prob

/-- The first-stage strategy fails either the diffuseness check or the tighter
duality-gap check. The event depends only on the first sweep and the true board. -/
def poorPilot (A : Fin n→Fin n→ℝ) (ε : ℝ) (k : ℕ) : Set (Tape n n) :=
  {ω | let B := empiricalBoard (offsetSample 0 k) ω
       ¬diffuse (Selector.p B,Selector.q B) ∨
       ∃ i j, ε/4 < rowPay A (Selector.q B) i-colPay A (Selector.p B) j}

omit [NeZero n] in
private theorem affine_score (k : ℕ) (a : Cell n n) (h : Past) (hd : diffuse (report (n:=n) k h))
    (A : Fin n→Fin n→ℝ) : (∑ b,weights k a h b*A b.1 b.2) =
      rowPay A (report (n:=n) k h).2 a.1-colPay A (report (n:=n) k h).1 a.2 := by
  classical
  simp only [weights,if_pos hd,gap_score]

theorem test_sound (k : ℕ) (hk : 0<k) (ε : ℝ) (he : 0<ε)
    {A : Fin n→Fin n→ℝ} {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c) :
    law E (error (test (n:=n) k ε) A ε) ≤ risk n k c ε := by
  let P := test (n:=n) k ε
  let H := length n k
  apply le_trans _ (holdout_errors k hk ε he hc E)
  apply measure_mono
  rintro ω ⟨t,ht,bad⟩
  obtain ⟨rfl,acc⟩ := (test_halt k ε ω t).mp ht.1
  have eq := stage_prefix P ω (Nat.le_add_right H H)
  change diffuse (report (n:=n) k (pastPrefix H (atStage P ω (H+H)))) ∧ _ at acc
  rw [eq] at acc
  change ¬Good A ε (report (n:=n) k (pastPrefix H (atStage P ω (H+H)))).1
    (report (n:=n) k (pastPrefix H (atStage P ω (H+H)))).2 at bad
  rw [eq] at bad
  by_contra! good
  apply bad
  apply good_of_gap (Selector.optimal _).1.1 (Selector.optimal _).2.1
  intro i j
  have dif := le_of_not_gt (fun h => good ⟨(i,j),h⟩)
  rw [affine_score k (i,j) _ acc.1] at dif
  have lo := (abs_le.mp dif).1
  linarith [acc.2 (i,j)]

theorem rejection (k : ℕ) (hk : 0<k) (ε : ℝ) (he : 0<ε)
    {A : Fin n→Fin n→ℝ} {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c) :
    let P := test (n:=n) k ε
    let H := length n k
    law E {ω | ¬stops P (H+H) ω} ≤ law E (poorPilot A ε k)+risk n k c ε := by
  let P := test (n:=n) k ε
  let H := length n k
  apply le_trans _ (add_le_add_left (holdout_errors k hk ε he hc E) _)
  apply (measure_mono _).trans (measure_union_le _ _)
  intro ω reject
  by_contra outside
  have notpoor : ω ∉ poorPilot A ε k := fun hu => outside (.inl hu)
  have good : ¬∃ a, ε/4 < |(gapBatch k a).readout H (atStage P ω (H+H)) -
      ∑ b,weights k a (atStage P ω H) b*A b.1 b.2| := fun hu => outside (.inr hu)
  unfold poorPilot at notpoor
  simp only [mem_setOf_eq,←first_board k ε ω] at notpoor
  have hd : diffuse (report (n:=n) k (atStage P ω H)) := by
    by_contra h; exact notpoor (.inl h)
  apply reject
  apply (test_halt k ε ω _).mpr
  refine ⟨rfl,?_⟩
  change diffuse (report (n:=n) k (pastPrefix H (atStage P ω (H+H)))) ∧ _
  rw [stage_prefix P ω (Nat.le_add_right H H)]
  refine ⟨hd,fun a => ?_⟩
  have dif := le_of_not_gt (fun h => good ⟨a,h⟩)
  rw [affine_score k a _ hd] at dif
  have hi := (abs_le.mp dif).2
  have target : rowPay A (report (n:=n) k (atStage P ω H)).2 a.1-colPay A (report (n:=n) k (atStage P ω H)).1 a.2 ≤ ε/4 :=
    le_of_not_gt (fun hh => notpoor (.inr ⟨a.1,a.2,hh⟩))
  linarith


/-- The complete data-driven rule. The last argument gives the maximum
number of samples per cell in the fallback sweep. -/
def learner (k k' : ℕ) (ε : ℝ) : Rule n n :=
  deadlineSweep (test k ε) (length n k+length n k) k'

theorem learner_correct (k k' : ℕ) (hk : 0<k) (hf : 0<k') {ε δ : ℝ} (he : 0<ε)
    (hd : 0<δ) {c : ℝ≥0} (hc : 0<c) (small : risk n k c ε ≤ ENNReal.ofReal (δ/2))
    (budget : 8*(c:ℝ)*log (2*n*n/(δ/2)) ≤ (k':ℝ)*ε^2) :
    globallyCorrect (learner (n:=n) k k' ε) c ε δ := by
  have ok := deadlineSweep_global (test (n:=n) k ε) (length n k+length n k) hf he
    (by linarith : 0≤δ/2) (by linarith : 0<δ/2) hc
    (fun B E => (test_sound k hk ε he hc E).trans small) budget
  simpa only [learner,add_halves] using ok

private theorem count_le_stop {d e : ℕ} (P : Rule d e) (ω : Tape d e) (t : ℕ)
    (h : stops P t ω) : count P ω ≤ (t:ℝ≥0∞) := by
  classical
  let s : ∃ j,stops P j ω := ⟨t,h⟩
  have first : firstStop P (Nat.find s) ω :=
    ⟨Nat.find_spec s,fun j => Nat.find_min s j.isLt⟩
  rw [count_eq_firstStop _ _ first]
  exact_mod_cast Nat.find_min' s h

/-- At each board the expected cost pays for two sweeps, with the final
sweep weighted by the probability that the pilot is poor or validation errs. -/
theorem learner_expected (k k' : ℕ) (hk : 0<k) (hf : 0<k') {ε : ℝ} (he : 0<ε)
    {A : Fin n→Fin n→ℝ} {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c) :
    expected (learner k k' ε) E ≤ (length n k+length n k:ℕ) +
      (length n k':ℝ≥0∞)*(law E (poorPilot A ε k)+risk n k c ε) := by
  classical
  let P := test (n:=n) k ε
  let H := length n k+length n k
  let U := length n k'
  let S := {ω | ¬stops P H ω}
  have sm : MeasurableSet S := (stops_measurable P H).compl
  have up : 0<U := by
    change 0<sweepLength n n k'
    rw [sweepLength_eq]
    exact Nat.mul_pos (Nat.mul_pos (NeZero.pos n) (NeZero.pos n)) hf
  have path ω : count (learner (n:=n) k k' ε) ω ≤ (H:ℝ≥0∞)+S.indicator (fun _ => (U:ℝ≥0∞)) ω := by
    by_cases a : ω∈S
    · rw [Set.indicator_of_mem a,←Nat.cast_add]
      exact count_le_stop _ _ _ ((deadlineSweep_stops_iff P H k' ω _).mpr (.inr ⟨by omega,rfl⟩))
    · rw [Set.indicator_of_not_mem a,add_zero]
      have st : stops P H ω := not_not.mp a
      exact count_le_stop _ _ _ ((deadlineSweep_stops_iff P H k' ω _).mpr (.inl ⟨le_rfl,st⟩))
  apply (lintegral_mono path).trans
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_indicator sm,
    lintegral_const,Measure.restrict_apply_univ]
  exact add_le_add_left (mul_le_mul_left' (rejection k hk ε he hc E) _) _

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Holdout
