import MatrixGames.EquilibriumCertificates.PreliminaryScanLaw
import MatrixGames.EquilibriumCertificates.BoundedPrefixDecision

/-! # A measurable learner selected by a rounded first scan -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Scan
open MeasureTheory ProbabilityTheory Set Function FiniteChannel
open scoped NNReal ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

def readCenter (h : Past) : Labels n m := rounded (fun i => h.2 (time i).val)
omit [NeZero n] [NeZero m] in
theorem readCenter_m : Measurable (readCenter (n:=n) (m:=m)) :=
  rounded_m.comp (measurable_pi_lambda _ (fun _ => (measurable_pi_apply _).comp measurable_snd))

def tailView (K t : ℕ) (h : Past) : Past := (h.1,fun u => if u<t then h.2 (K+u) else 0)
theorem tailView_m (K t : ℕ) : Measurable (tailView K t) := by
  apply measurable_fst.prodMk; apply measurable_pi_lambda
  intro u; by_cases ht : u<t
  · simpa only [if_pos ht] using (measurable_snd.eval (a:=K+u) : Measurable (fun h : Past => h.2 (K+u)))
  · simp only [if_neg ht]; exact measurable_const

omit [NeZero n] [NeZero m] in
private theorem chosen_m {X : Type*} [MeasurableSpace X] (t : ℕ)
    (f : Labels n m→Past→X) (mf : ∀ z,Measurable (f z)) :
    Measurable (fun h : Past => f (readCenter h) (tailView (length n m) t h)) :=
  (measurable_from_prod_countable (f:=fun w : Past×Labels n m => f w.2 w.1) mf).comp
    ((tailView_m _ _).prodMk readCenter_m)

def select (P : Labels n m→Rule n m) : Rule n m where
  cell t h := if t<length n m then visit t else (P (readCenter h)).cell (t-length n m) (tailView (length n m) (t-length n m) h)
  halt t h := if t<length n m then false else (P (readCenter h)).halt (t-length n m) (tailView (length n m) (t-length n m) h)
  advice t h := (P (readCenter h)).advice (t-length n m) (tailView (length n m) (t-length n m) h)
  cell_m t := by
    by_cases ht : t<length n m
    · simpa only [if_pos ht] using (measurable_const : Measurable (fun _ : Past => visit (n:=n) (m:=m) t))
    · simp only [if_neg ht]; exact chosen_m _ _ (fun z => (P z).cell_m _)
  halt_m t := by
    by_cases ht : t<length n m
    · simpa only [if_pos ht] using (measurable_const : Measurable (fun _ : Past => false))
    · simp only [if_neg ht]; exact chosen_m _ _ (fun z => (P z).halt_m _)
  advice_m _ := chosen_m _ _ (fun z => (P z).advice_m _)

theorem center_after (P : Labels n m→Rule n m) (w : Tape n m) {t : ℕ} (ht : length n m≤t) :
    readCenter (atStage (select P) w t)=rounded (initial w) := by
  funext a
  have pre := (time a).isLt
  change ⌊history (select P) w t (time a).val⌋=_
  rw [history_recorded _ _ (pre.trans_le ht)]
  change ⌊w (some ((time a).val,if (time a).val<length n m then visit (time a).val else _))⌋=_
  simp only [if_pos pre,visit_time]; rfl

omit [NeZero n] [NeZero m] in
private theorem future_zero (P : Rule n m) (w : Tape n m) {u t : ℕ} (ht : t≤u) : history P w t u=0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [history,Function.update_of_ne (by omega)]; exact ih (by omega)

theorem selected_stage (P : Labels n m→Rule n m) (w : Tape n m) (t : ℕ) :
    tailView (length n m) t (atStage (select P) w (length n m+t)) =
      atStage (P (rounded (initial w))) (future w) t := by
  let K := length n m
  induction t using Nat.strong_induction_on with
  | h t ih =>
    apply Prod.ext
    · rfl
    · funext u
      change (if u<t then history (select P) w (K+t) (K+u) else 0)=history _ _ t u
      by_cases early : u<t
      · rw [if_pos early,history_recorded _ _ (Nat.add_lt_add_left early K),history_recorded _ _ early]
        change w (some (K+u,(select P).cell (K+u) _)) = w (some (K+u,_))
        apply congrArg (fun a : Cell n m => w (some (K+u,a)))
        change (if K+u<K then _ else (P _).cell (K+u-K) _) = _
        rw [if_neg (by omega),Nat.add_sub_cancel_left,center_after P w (Nat.le_add_right K u),ih u early]
      · rw [if_neg early,future_zero _ _ (Nat.le_of_not_lt early)]

theorem stop_after (P : Labels n m→Rule n m) (w : Tape n m) (t : ℕ) :
    stops (select P) (length n m+t) w ↔ stops (P (rounded (initial w))) t (future w) := by
  let K := length n m
  change (if K+t<K then false else (P _).halt (K+t-K) _)=true ↔ _
  rw [if_neg (by omega),Nat.add_sub_cancel_left,center_after P w (Nat.le_add_right K t),selected_stage]
  rfl

theorem advice_after (P : Labels n m→Rule n m) (w : Tape n m) (t : ℕ) :
    (select P).advice (length n m+t) (atStage (select P) w (length n m+t)) =
      (P (rounded (initial w))).advice t (atStage (P (rounded (initial w))) (future w) t) := by
  change (P _).advice (length n m+t-length n m) _=_
  rw [Nat.add_sub_cancel_left,center_after P w (Nat.le_add_right _ t),selected_stage]

theorem first_after (P : Labels n m→Rule n m) (w : Tape n m) {t : ℕ}
    (st : firstStop (P (rounded (initial w))) t (future w)) : firstStop (select P) (length n m+t) w := by
  refine ⟨(stop_after ..).mpr st.1,?_⟩
  intro j e
  by_cases pre : (j:ℕ)<length n m
  · change (if (j:ℕ)<length n m then false else _)=true at e; rw [if_pos pre] at e; contradiction
  · have eq : (j:ℕ)=length n m+((j:ℕ)-length n m) := by omega
    rw [eq] at e
    exact st.2 ⟨(j:ℕ)-length n m,by have := j.isLt; omega⟩ ((stop_after ..).mp e)

theorem scan_count {H : ℕ} (P : Labels n m→Rule n m) (cap : ∀ z,before (P z) H) (w : Tape n m) :
    count (select P) w=(length n m:ℝ≥0∞)+count (P (rounded (initial w))) (future w) := by
  obtain ⟨t,_,st⟩ := cap (rounded (initial w)) (future w)
  rw [count_eq_firstStop _ _ (first_after P w st),count_eq_firstStop _ _ st,Nat.cast_add]

theorem scan_error {H : ℕ} (P : Labels n m→Rule n m) (cap : ∀ z,before (P z) H)
    (A : Fin n→Fin m→ℝ) (ε : ℝ) (w : Tape n m) :
    w∈error (select P) A ε ↔ future w∈error (P (rounded (initial w))) A ε := by
  obtain ⟨t,_,st⟩ := cap (rounded (initial w)) (future w)
  have fs := first_after P w st
  have unique {Q : Rule n m} {z : Tape n m} {i j : ℕ} (fi : firstStop Q i z) (fj : firstStop Q j z) : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (fj.2 ⟨_,h⟩ fi.1)
    · exact h
    · exact False.elim (fi.2 ⟨_,h⟩ fj.1)
  constructor
  · rintro ⟨j,p,bad⟩; rw [unique p fs,advice_after] at bad; exact ⟨_,st,bad⟩
  · rintro ⟨j,p,bad⟩; rw [unique p st] at bad; exact ⟨_,fs,by simpa only [advice_after] using bad⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Scan
