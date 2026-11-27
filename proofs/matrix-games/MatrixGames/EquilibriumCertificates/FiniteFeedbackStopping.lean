import MatrixGames.EquilibriumCertificates.FiniteFeedbackRule

/-! # Pathwise cost and returned answer of a finite binned experiment -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m H : ℕ} {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]

def chargedTime {R : Type*} (U : ℕ) (out : ℕ×Option R) :=
  out.1 + (if out.2.isNone then U else 0)

theorem terminal_iff (D : Implementation n m H Y Ω) (w : Tape n m) (t u : ℕ) (x : Option (Answer n m)) :
    trueState D w t=.inl (u,x) ↔ result D w=(u,x) ∧ u≤t := by
  have last : trueState D w H=.inl (result D w) := bounded_terminal .. 
  constructor
  · intro st
    have clock := (terminal_time D.program H _ _ t st).1
    rcases le_total H t with h|h
    · exact ⟨Sum.inl.inj ((terminal_absorbs D.program H _ _ h last).symm.trans st),clock⟩
    · exact ⟨Sum.inl.inj (last.symm.trans (terminal_absorbs D.program H _ _ h st)),clock⟩
  · rintro ⟨out,le⟩
    rw [out] at last
    exact terminal_absorbs D.program H _ _ le (terminal_time D.program H _ _ H last).2

theorem unsaved (D : Implementation n m H Y Ω) (w : Tape n m) {u t : ℕ} {x : Option (Answer n m)}
    (out : result D w=(u,x)) (early : t<u) : ∃ s, trueState D w t=.inr s := by
  cases eq : trueState D w t with
  | inr s => exact ⟨s,rfl⟩
  | inl s =>
    rcases s with ⟨v,y⟩
    obtain ⟨same,lo⟩ := (terminal_iff D w t v y).mp eq
    rw [out] at same; cases same; omega

variable [NeZero n] [NeZero m]

theorem stops_representation (D : Implementation n m H Y Ω) (k t : ℕ) (w : Tape n m) :
    stops (learner D k) t w ↔ haltAt k t (trueState D w t)=true := by
  change haltAt k t (state D t (atStage (learner D k) w t))=true ↔ _
  rw [state_on_tape]

theorem first_at_charge (D : Implementation n m H Y Ω) (k : ℕ) (w : Tape n m) :
    firstStop (learner D k) (chargedTime (sweepLength n m k) (result D w)) w := by
  let U := sweepLength n m k
  obtain ⟨u,x,out⟩ : ∃ u x, result D w=(u,x) := ⟨(result D w).1,(result D w).2,rfl⟩
  cases x with
  | none =>
    rw [out]; change firstStop (learner D k) (u+U) w
    refine ⟨(stops_representation ..).mpr ?_,?_⟩
    · rw [(terminal_iff D w (u+U) u none).mpr ⟨out,by omega⟩]; simp [haltAt,U]
    · intro j st
      rw [stops_representation] at st
      by_cases early : j.val<u
      · obtain ⟨s,e⟩ := unsaved D w out early; rw [e] at st; contradiction
      · rw [(terminal_iff D w j u none).mpr ⟨out,by omega⟩] at st
        have eq : j.val=u+U := of_decide_eq_true st
        exact (Nat.ne_of_lt j.isLt) eq
  | some x =>
    rw [out]; change firstStop (learner D k) (u+0) w
    rw [Nat.add_zero]
    refine ⟨(stops_representation ..).mpr ?_,?_⟩
    · rw [(terminal_iff D w u u (some x)).mpr ⟨out,le_rfl⟩]; rfl
    · intro j st
      obtain ⟨s,e⟩ := unsaved D w out j.isLt
      rw [stops_representation,e] at st; contradiction

theorem learner_count (D : Implementation n m H Y Ω) (k : ℕ) (w : Tape n m) :
    count (learner D k) w=(chargedTime (sweepLength n m k) (result D w):ℕ) :=
  count_eq_firstStop _ _ (first_at_charge D k w)

def trueRescue (u k : ℕ) (w : Tape n m) : Answer n m :=
  let B := empiricalBoard (offsetSample u k) w
  (Selector.p B,Selector.q B)

theorem rescue_data (D : Implementation n m H Y Ω) (k : ℕ) (w : Tape n m) (u : ℕ)
    (out : result D w=(u,none)) :
    rescueBoard (n:=n) (m:=m) u k (atStage (learner D k) w (u+sweepLength n m k)) =
      empiricalBoard (offsetSample u k) w := by
  let P := learner D k
  funext i j
  apply congrArg (fun z : ℝ => z/k)
  apply Finset.sum_congr rfl
  intro a _
  let t := u+(slot k (i,j) a:ℕ)
  have st : state D t (atStage P w t)=.inl (u,none) := (state_on_tape D k w t).trans
    ((terminal_iff D w t u none).mpr ⟨out,by dsimp [t]; omega⟩)
  change history P w (u+sweepLength n m k) t=_
  rw [history_recorded _ _ (Nat.add_lt_add_left (slot k (i,j) a).isLt u)]
  change w (some (t, queryAt k t (state D t (atStage P w t))))=_
  rw [st]; simp only [queryAt,t,Nat.add_sub_cancel_left,sweepVisit_slot]; rfl

theorem learner_recommendation (D : Implementation n m H Y Ω) (k : ℕ) (w : Tape n m) :
    let out := result D w
    let t := chargedTime (sweepLength n m k) out
    (learner D k).advice t (atStage (learner D k) w t)=out.2.elim (trueRescue out.1 k w) id := by
  obtain ⟨u,x,ex⟩ : ∃ u x, result D w=(u,x) := ⟨_,_,rfl⟩
  cases x with
  | none =>
    simp only [ex,chargedTime,Option.isNone_none,ite_true,Option.elim_none]
    change answerAt k _ (state D _ (atStage (learner D k) w _))=_
    rw [state_on_tape,(terminal_iff ..).mpr ⟨ex,by omega⟩]
    change (Selector.p (rescueBoard u k _),Selector.q (rescueBoard u k _))=_
    rw [rescue_data D k w u ex]; rfl
  | some x =>
    simp only [ex,chargedTime,Option.isNone_some,Bool.false_eq_true,ite_false,Nat.add_zero,Option.elim_some,id_eq]
    change answerAt k _ (state D _ (atStage (learner D k) w _))=_
    rw [state_on_tape,(terminal_iff ..).mpr ⟨ex,le_rfl⟩]; rfl

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
