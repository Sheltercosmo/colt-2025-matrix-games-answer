import MatrixGames.EquilibriumCertificates.FiniteChannelRealization
import Mathlib.MeasureTheory.Function.Floor

/-! # One observation per cell followed by an independent finite experiment

The first scan uses no private randomness. Its rounded observations can
select a subsequent adaptive rule. The original private seed remains
independent of the scan and of the future observations.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Scan
open MeasureTheory ProbabilityTheory Set Function FiniteChannel
open scoped ENNReal NNReal
noncomputable section
variable {n m H : ℕ} {A : Fin n→Fin m→ℝ} {c : ℝ≥0}
local instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

abbrev Board (n m : ℕ) := Cell n m→ℝ
abbrev Labels (n m : ℕ) := Cell n m→ℤ
abbrev length (n m : ℕ) := Fintype.card (Cell n m)
def time (a : Cell n m) : Fin (length n m) := Fintype.equivFin _ a
def visit [NeZero n] [NeZero m] (t : ℕ) : Cell n m :=
  if h : t<length n m then (Fintype.equivFin _).symm ⟨t,h⟩ else default
theorem visit_time [NeZero n] [NeZero m] (a : Cell n m) : visit (time a).val=a := by
  unfold visit; rw [dif_pos (time a).isLt]; exact (Fintype.equivFin _).symm_apply_apply _

def initial (ω : Tape n m) : Board n m := fun a => ω (some ((time a).val,a))
def rounded (a : Board n m) : Labels n m := fun i => ⌊a i⌋
theorem rounded_m : Measurable (rounded (n:=n) (m:=m)) := measurable_pi_lambda _ (fun i => (measurable_pi_apply i).floor)

def future (ω : Tape n m) : Tape n m
  | none => ω none
  | some (t,a) => ω (some (length n m +t,a))

private def indices : (Cell n m ⊕ Option (Slots n m H)) → Index n m
  | .inl a => some ((time a).val,a)
  | .inr none => none
  | .inr (some (t,a)) => some (length n m+t.val,a)

private theorem indices_injective : Injective (indices (n:=n) (m:=m) (H:=H)) := by
  rintro (a|j) (b|i) h
  · exact congrArg Sum.inl (congrArg Prod.snd (Option.some.inj h))
  · cases i with
    | none => contradiction
    | some p =>
      have htime := congrArg Prod.fst (Option.some.inj h)
      change (time a).val=length n m+p.1.val at htime
      have := (time a).isLt; omega
  · cases j with
    | none => contradiction
    | some p =>
      have htime := congrArg Prod.fst (Option.some.inj h)
      change length n m+p.1.val=(time b).val at htime
      have := (time b).isLt; omega
  · rcases j with _|⟨s,a⟩ <;> rcases i with _|⟨t,b⟩
    · rfl
    · contradiction
    · contradiction
    · have p := Option.some.inj h
      have su := congrArg Prod.fst p
      have ab := congrArg Prod.snd p
      exact congrArg Sum.inr (congrArg some (Prod.ext (Fin.ext (Nat.add_left_cancel su)) ab))

/-- The full vector of initial payoffs and the future potential table with
its private seed have exactly the independent product law. -/
theorem split (E : CellLaws A c) (H : ℕ) :
    MeasurePreserving (fun w : Tape n m => (initial w,rawPrefix H (future w))) (law E)
      ((Measure.pi E.marginal).prod ((Measure.pi fun i : Slots n m H => E.marginal i.2).prod seedLaw)) := by
  let ι := Cell n m ⊕ Option (Slots n m H)
  let ix := indices (n:=n) (m:=m) (H:=H)
  let d (u : ι) := distribution E (ix u)
  letI (u : ι) : IsProbabilityMeasure (d u) := inferInstanceAs (IsProbabilityMeasure (distribution E _))
  have pick : MeasurePreserving (fun w : Tape n m => fun u : ι => w (ix u)) (law E) (Measure.pi d) := by
    refine ⟨measurable_pi_lambda _ (fun _ => measurable_pi_apply _),?_⟩
    have ind := (independent_coordinates E).precomp (indices_injective (n:=n) (m:=m) (H:=H))
    have μ := (iIndepFun_iff_map_fun_eq_pi_map (fun j => (measurable_pi_apply (ix j)).aemeasurable)).mp ind
    exact μ.trans (congrArg Measure.pi (funext (fun u => marginal_map E _)))
  let p (j : Option (Slots n m H)) := d (.inr j)
  letI (j : Option (Slots n m H)) : IsProbabilityMeasure (p j) := inferInstanceAs (IsProbabilityMeasure (d (.inr j)))
  letI (j : Cell n m) := E.probability j
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option (Slots n m H) => ℝ)
  have unpack : MeasurePreserving e.symm ((Measure.pi fun i => p (some i)).prod (p none)) (Measure.pi p) :=
    ⟨e.symm.measurable,Measure.pi_map_piOptionEquivProd p⟩
  have first := (measurePreserving_sumPiEquivProdPi d).comp pick
  exact ((MeasurePreserving.id (Measure.pi E.marginal)).prod (MeasurePreserving.symm e.symm unpack)).comp first

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Scan
