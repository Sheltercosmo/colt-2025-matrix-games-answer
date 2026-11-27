import MatrixGames.EquilibriumCertificates.FiniteFeedbackMeasurability
import MatrixGames.EquilibriumCertificates.BoundedHorizonApproximation

/-! # A binned query program with immediate fresh fallback

The rule computes a channel outcome only for the cell it actually queried.
A deferral at time u launches an empirical sweep at that same time. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m H : ℕ} {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]

structure Implementation (n m H : ℕ) (Y Ω : Type*) [MeasurableSpace Y] [MeasurableSpace Ω] where
  encoder : RandomizedEncoder n m (Option Y)
  decode : ℝ → (Slots n m H → ℝ) × Ω
  decode_m : Measurable decode
  program : Program n m Y Ω (Answer n m)

def fromPast (D : Implementation n m H Y Ω) (p : Past) : Input n m Y :=
  fun t a => if ht : t<H then D.encoder.symbol a (p.2 t,(D.decode p.1).1 (⟨t,ht⟩,a)) else none

def state (D : Implementation n m H Y Ω) (t : ℕ) (p : Past) :=
  run D.program H (D.decode p.1).2 (fromPast D p) t

def bins (D : Implementation n m H Y Ω) (w : Tape n m) (i : Slots n m H) :=
  D.encoder.symbol i.2 (w (some (i.1.val,i.2)),(D.decode (w none)).1 i)

def trueState (D : Implementation n m H Y Ω) (w : Tape n m) (t : ℕ) :=
  run D.program H (D.decode (w none)).2 (extend H (bins D w)) t

def result (D : Implementation n m H Y Ω) (w : Tape n m) :=
  lastRecord D.program H (D.decode (w none)).2 (bins D w)

theorem state_m (D : Implementation n m H Y Ω) (t : ℕ) : Measurable (state D t) := by
  apply run_m D.program H (D.decode_m.comp measurable_fst).snd
  intro u a; unfold fromPast; split
  · exact (D.encoder.measurable_symbol a).comp (((measurable_pi_apply u).comp measurable_snd).prodMk
      ((measurable_pi_apply _).comp (D.decode_m.comp measurable_fst).fst))
  · exact measurable_const

theorem result_m (D : Implementation n m H Y Ω) : Measurable (result D) := by
  have bm : Measurable (bins D) := by
    apply measurable_pi_lambda; intro i
    exact (D.encoder.measurable_symbol i.2).comp ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).comp (D.decode_m.comp (measurable_pi_apply _)).fst))
  exact (lastRecord_m D.program H).comp (bm.prodMk (D.decode_m.comp (measurable_pi_apply none)).snd)

def rescueBoard (u k : ℕ) (h : Past) (i : Fin n) (j : Fin m) : ℝ :=
  (∑ a : Fin k, h.2 (u+(slot k (i,j) a:ℕ)))/k

def rescueAnswer [NeZero n] [NeZero m] (u k : ℕ) (h : Past) : Answer n m :=
  let B := rescueBoard (n:=n) (m:=m) u k h
  (Selector.p B,Selector.q B)

theorem rescue_m [NeZero n] [NeZero m] (k : ℕ) :
    Measurable (fun v : Past×ℕ => rescueAnswer (n:=n) (m:=m) v.2 k v.1) := by
  apply measurable_from_prod_countable; intro u
  have mm : Measurable (rescueBoard (n:=n) (m:=m) u k) := by unfold rescueBoard; fun_prop
  exact (Selector.measurable_p.comp mm).prodMk (Selector.measurable_q.comp mm)

variable [NeZero n] [NeZero m]

def queryAt (k t : ℕ) : State n m Y (Answer n m) → Cell n m
  | .inr (_,a) => a
  | .inl (u,none) => sweepVisit k (t-u)
  | .inl (_,some _) => default

def haltAt (k t : ℕ) : State n m Y (Answer n m) → Bool
  | .inr _ => false
  | .inl (_,some _) => true
  | .inl (u,none) => decide (t=u+sweepLength n m k)

def answerAt (k : ℕ) (p : Past) : State n m Y (Answer n m) → Answer n m
  | .inr _ => default
  | .inl (_,some x) => x
  | .inl (u,none) => rescueAnswer u k p

private theorem query_m (k t : ℕ) : Measurable (queryAt (n:=n) (m:=m) (Y:=Y) k t) := by
  apply measurable_sum _ measurable_snd
  have F := optionCases (measurable_snd : Measurable (Prod.snd : (ℕ×Option (Answer n m)) → _))
    (f:=fun s => sweepVisit k (t-s.1)) (l:=fun _ _ => (default : Cell n m))
    ((measurable_of_countable (fun u : ℕ => sweepVisit (n:=n) (m:=m) k (t-u))).comp measurable_fst) measurable_const
  convert F using 1; funext x; rcases x with ⟨u,(_|v)⟩ <;> rfl

omit [NeZero n] [NeZero m] in
private theorem halt_m (k t : ℕ) : Measurable (haltAt (n:=n) (m:=m) (Y:=Y) k t) := by
  apply measurable_sum _ measurable_const
  have F := optionCases (measurable_snd : Measurable (Prod.snd : (ℕ×Option (Answer n m)) → _))
    (f:=fun s => decide (t=s.1+sweepLength n m k)) (l:=fun _ _ => true)
    ((measurable_of_countable (fun u : ℕ => decide (t=u+sweepLength n m k))).comp measurable_fst) measurable_const
  convert F using 1; funext x; rcases x with ⟨u,(_|v)⟩ <;> rfl

set_option maxHeartbeats 900000 in
private theorem answer_m (D : Implementation n m H Y Ω) (k t : ℕ) :
    Measurable (fun h => answerAt k h (state D t h)) := by
  let F (h : Past) (s : ℕ×Option (Answer n m)) : Answer n m := s.2.elim (rescueAnswer s.1 k h) id
  let V := Past×(ℕ×Option (Answer n m))
  let back (x : V) : Answer n m := rescueAnswer x.2.1 k x.1
  have back_m : Measurable back := by
    let pr (x : V) : Past×ℕ := (x.1,x.2.1)
    have pm : Measurable pr := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    change Measurable ((fun w : Past×ℕ => rescueAnswer (n:=n) (m:=m) w.2 k w.1) ∘ pr)
    exact (rescue_m (n:=n) (m:=m) k).comp pm
  have fm : Measurable (fun x : V => F x.1 x.2) := by
    have b := optionCases (measurable_snd.comp measurable_snd :
      Measurable (fun x : Past×(ℕ×Option (Answer n m)) => x.2.2))
      (f:=back) (l:=fun (_ : V) (r : Answer n m) => r) back_m measurable_snd
    convert b using 1; funext x; rcases x with ⟨h,u,(_|r)⟩ <;> rfl
  have b := sumCases (state_m D t) (f:=F) (l:=fun _ _ => (default : Answer n m)) fm measurable_const
  convert b using 1; funext x
  cases eq : state D t x with
  | inl s => rcases s with ⟨u,(_|r)⟩ <;> rfl
  | inr s => rfl

def learner (D : Implementation n m H Y Ω) (k : ℕ) : Rule n m where
  cell t p := queryAt k t (state D t p)
  halt t p := haltAt k t (state D t p)
  advice t p := answerAt k p (state D t p)
  cell_m t := (query_m k t).comp (state_m D t)
  halt_m t := (halt_m k t).comp (state_m D t)
  advice_m t := answer_m D k t

omit [NeZero n] [NeZero m] in
theorem run_prefix {R : Type*} [MeasurableSpace R] (P : Program n m Y Ω R) (H : ℕ) (z : Ω)
    {f g : Input n m Y} (t : ℕ) (same : ∀ s<t,∀ a,f s a=g s a) : run P H z f t=run P H z g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih (fun s h => same s (by omega)),show f t=g t from funext (same t (by omega))]

theorem state_on_tape (D : Implementation n m H Y Ω) (k : ℕ) (w : Tape n m) (t : ℕ) :
    state D t (atStage (learner D k) w t)=trueState D w t := by
  let P := learner D k
  have old (s : ℕ) : (atStage P w s).1=w none := rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    have prefixEq : run D.program H (D.decode (w none)).2 (fromPast D (atStage P w (t+1))) t =
        run D.program H (D.decode (w none)).2 (fromPast D (atStage P w t)) t := by
      apply run_prefix; intro s hs a
      unfold fromPast
      change (if h : s<H then D.encoder.symbol a (history P w (t+1) s,_) else none) =
        (if h : s<H then D.encoder.symbol a (history P w t s,_) else none)
      rw [history_recorded P w (show s<t+1 by omega),history_recorded P w hs]
      rfl
    have start : run D.program H (D.decode (w none)).2 (fromPast D (atStage P w t)) t = trueState D w t := ih
    change next D.program H t (D.decode (w none)).2 (fromPast D (atStage P w (t+1)) t)
      (run D.program H (D.decode (w none)).2 (fromPast D (atStage P w (t+1))) t) =
      next D.program H t (D.decode (w none)).2 (extend H (bins D w) t) (trueState D w t)
    rw [prefixEq,start]
    cases eq : trueState D w t with
    | inl s => rfl
    | inr s =>
      rcases s with ⟨x,a⟩
      have ht := active_before D.program H _ _ eq
      have queried : P.cell t (atStage P w t)=a := by change queryAt k t (state D t (atStage P w t))=a; rw [ih,eq]; rfl
      have data : fromPast D (atStage P w (t+1)) t a=extend H (bins D w) t a := by
        simp only [fromPast,extend,dif_pos ht]
        change D.encoder.symbol a (history P w (t+1) t,_) = _
        rw [history_recorded P w (Nat.lt_succ_self _),queried]; rfl
      simp only [next,data]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
