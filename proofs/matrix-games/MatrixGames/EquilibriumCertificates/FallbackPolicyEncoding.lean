import MatrixGames.EquilibriumCertificates.LatticeFeedbackProgram
import MatrixGames.EquilibriumCertificates.FiniteTableOracle

/-! Translation between a measurable public-history program and a complete private contingency table. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
open MeasureTheory Function FiniteExperiment
noncomputable section
variable {n m : ℕ} {Y O R Ω : Type*} [MeasurableSpace Y] [MeasurableSpace O] [MeasurableSpace R] [MeasurableSpace Ω]
abbrev Tables (n m : ℕ) (Y O : Type*) := FiniteExperiment.Plan (Cell n m) Y (Unit⊕O)
abbrev History (n m : ℕ) (Y : Type*) := PublicHistory (Cell n m) Y

def asPath (h : History n m Y) : PublicPath n m Y := fun t => h[t]?
def asList (t : ℕ) (p : PublicPath n m Y) : History n m Y := (List.ofFn fun i : Fin t => p i.val).filterMap id

theorem asList_path (h : History n m Y) : asList h.length (asPath h)=h := by
  have eq : (fun j : Fin h.length => asPath h j.val) = fun j => some (h.get j) := by
    funext j; simp [asPath,j.isLt]
  simp [asList,eq,←List.map_ofFn,List.ofFn_get]

theorem asPath_snoc (h : History n m Y) (a : Cell n m) (y : Y) :
    update (asPath h) h.length (some (a,y))=asPath (h++[(a,y)]) := by
  funext t
  by_cases ht : t<h.length
  · simp [asPath,update_of_ne (Nat.ne_of_lt ht),List.getElem?_append_left ht]
  · rw [show asPath (h++[(a,y)]) t=[(a,y)][t-h.length]? from List.getElem?_append_right (by omega)]
    by_cases eq : t=h.length
    · subst t; simp
    · have d : t-h.length≠0 := by omega
      simp [asPath,update_of_ne eq,List.getElem?_eq_none (by omega : h.length≤t),
        List.getElem?_eq_none (by simp;omega : [(a,y)].length≤t-h.length)]

def encodeAction (f : R→O) : Option R⊕Cell n m → (Unit⊕O)⊕Cell n m
  | .inl none => .inl (.inl ())
  | .inl (some x) => .inl (.inr (f x))
  | .inr q => .inr q

def decodeAction (f : O→R) : (Unit⊕O)⊕Cell n m→Option R⊕Cell n m
  | .inl (.inl _) => .inl none
  | .inl (.inr x) => .inl (some (f x))
  | .inr q => .inr q

theorem encodeAction_m (f : R→O) (mf : Measurable f) : Measurable (encodeAction (n:=n) (m:=m) f) := by
  let v : Option R → (Unit⊕O)⊕Cell n m := fun a => match a with
    | none => .inl (.inl ())
    | some x => .inl (.inr (f x))
  have mv : Measurable v := by
    exact optionCases (g:=id) measurable_id
      (f:=fun _ => (Sum.inl (Sum.inl ()) : (Unit⊕O)⊕Cell n m))
      (l:=fun _ x => (Sum.inl (Sum.inr (f x)) : (Unit⊕O)⊕Cell n m))
      measurable_const (measurable_inl.comp (measurable_inr.comp (mf.comp measurable_snd)))
  convert mv.sumElim (measurable_inr (α:=Unit⊕O) (β:=Cell n m)) using 1
  funext a; rcases a with ((_ | x) | q) <;> rfl

theorem decodeAction_m (f : O→R) (mf : Measurable f) : Measurable (decodeAction (n:=n) (m:=m) f) :=
  (measurable_const.sumElim (measurable_inl.comp (some_m.comp mf))).sumElim measurable_inr

def encodeProgram (P : Program n m Y Ω R) (f : R→O) (z : Ω) : Tables n m Y O := fun h =>
  encodeAction f (P.choose h.length (z,asPath h))

theorem encodeProgram_m (P : Program n m Y Ω R) {f : R→O} (mf : Measurable f) :
    Measurable (encodeProgram P f) := measurable_pi_lambda _ fun h =>
  (encodeAction_m f mf).comp ((P.choose_m h.length).comp (measurable_id.prodMk measurable_const))

def decodeProgram [Countable Y] [MeasurableSingletonClass Y] (f : O→R) (mf : Measurable f) :
    Program n m Y (Tables n m Y O) R where
  choose t w := decodeAction f (w.1 (asList t w.2))
  choose_m t := by
    let F (u : Fin t→Option (Cell n m×Y)) := (List.ofFn u).filterMap id
    let ev : Tables n m Y O×(Fin t→Option (Cell n m×Y)) → (Unit⊕O)⊕Cell n m := fun x => x.1 (F x.2)
    have mev : Measurable ev := measurable_from_prod_countable (fun j => measurable_pi_apply (F j))
    apply (decodeAction_m f mf).comp
    exact mev.comp (measurable_fst.prodMk (measurable_pi_lambda _ fun j => (measurable_pi_apply j.val).comp measurable_snd))

theorem encode_decode [Countable Y] [MeasurableSingletonClass Y] (f : O→R) (mf : Measurable f) (p : Tables n m Y O) :
    encodeProgram (decodeProgram (n:=n) (m:=m) f mf) id p =
      (fun h => (p h).map (Sum.map id f) id) := by
  funext h
  simp only [encodeProgram,decodeProgram,asList_path]
  rcases p h with ((u|o)|q)
  · cases u; rfl
  · rfl
  · rfl

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
