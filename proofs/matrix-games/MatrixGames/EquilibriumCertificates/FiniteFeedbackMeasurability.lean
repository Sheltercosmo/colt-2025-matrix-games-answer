import MatrixGames.EquilibriumCertificates.FiniteFeedbackProgram

/-! # Measurability of an adaptive finite observation program -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Function
noncomputable section
variable {W S T Z : Type*} [MeasurableSpace W] [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Z]

theorem sumCases {g : W→S⊕T} (gm : Measurable g) {f : W→S→Z} {l : W→T→Z}
    (fm : Measurable (fun x : W×S => f x.1 x.2)) (lm : Measurable (fun x : W×T => l x.1 x.2)) :
    Measurable (fun w => match g w with | .inl a => f w a | .inr b => l w b) := by
  have mp := (MeasurableEquiv.prodSumDistrib W S T).measurable.comp (measurable_id.prodMk gm)
  convert (fm.sumElim lm).comp mp using 1
  funext w
  change (match g w with | .inl a => f w a | .inr b => l w b) = Sum.elim _ _ ((MeasurableEquiv.prodSumDistrib W S T) (w,g w))
  cases g w <;> rfl

theorem optionCases {g : W→Option S} (gm : Measurable g) {f : W→Z} {l : W→S→Z}
    (fm : Measurable f) (lm : Measurable (fun x : W×S => l x.1 x.2)) :
    Measurable (fun w => match g w with | none => f w | some a => l w a) := by
  have op : Measurable (fun w => (Equiv.optionEquivSumPUnit.{0} S) (g w)) := optionMap_m.comp gm
  have r : Measurable (fun x : W×PUnit => f x.1) := fm.comp measurable_fst
  convert sumCases (f:=l) (l:=fun w (_ : PUnit) => f w) op lm r using 1
  funext w; cases g w <;> rfl

variable {n m H : ℕ} {Ω Y R : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace R]

theorem inspect_m (P : Program n m Y Ω R) (H t : ℕ) :
    Measurable (fun w : Ω × PublicPath n m Y => inspect P H t w.1 w.2) := by
  let W := Ω × PublicPath n m Y
  let F (_ : W) (x : Option R) : State n m Y R := .inl (t,x)
  let L (w : W) (a : Cell n m) : State n m Y R := if t<H then .inr (w.2,a) else .inl (t,none)
  have fm : Measurable (fun w : W×Option R => F w.1 w.2) :=
    measurable_inl.comp (measurable_const.prodMk measurable_snd)
  have lm : Measurable (fun w : W×Cell n m => L w.1 w.2) := by
    dsimp [L]; split
    · exact measurable_inr.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_const
  convert sumCases (P.choose_m t) (f:=F) (l:=L) fm lm using 1
  funext w; unfold inspect
  cases eq : P.choose t w <;> rfl

theorem next_m {w : W→State n m Y R} (wm : Measurable w) {z : W→Ω} (zm : Measurable z)
    {f : W→Cell n m→Option Y} (fm : ∀ a,Measurable (fun t => f t a))
    (P : Program n m Y Ω R) (H t : ℕ) : Measurable (fun v => next P H t (z v) (f v) (w v)) := by
  let V := W×(PublicPath n m Y×Cell n m)
  let inp (b : V) := f b.1 b.2.2
  let zero (_ : V) : State n m Y R := .inl (t+1,none)
  let add (b : V) (y : Y) := inspect P H (t+1) (z b.1) (update b.2.1 t (some (b.2.2,y)))
  have im : Measurable inp := (measurable_from_prod_countable (f:=fun b : W×Cell n m => f b.1 b.2)
    fm).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have append_m : Measurable (fun b : V × Y => (z b.1.1,update b.1.2.1 t (some (b.1.2.2,b.2)))) := by
    apply (zm.comp (measurable_fst.comp measurable_fst)).prodMk
    apply measurable_pi_lambda; intro j
    by_cases eq : j=t
    · subst j; simp only [update_self]
      exact some_m.comp (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
    · simp only [update_of_ne eq]
      exact ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).comp measurable_fst
  have am : Measurable (fun b : V×Y => add b.1 b.2) := (inspect_m P H (t+1)).comp append_m
  let branch (b : W) (s : PublicPath n m Y×Cell n m) := match inp (b,s) with
    | none => zero (b,s) | some y => add (b,s) y
  have bm : Measurable (fun b : V => branch b.1 b.2) := by
    exact optionCases im (f:=zero) (l:=add) measurable_const am
  let fin (_ : W) (s : ℕ×Option R) : State n m Y R := .inl s
  have done : Measurable (fun w : W×(ℕ×Option R) => fin w.1 w.2) := measurable_inl.comp measurable_snd
  convert sumCases wm (f:=fin) (l:=branch) done bm using 1
  funext b; cases eq : w b with
  | inl s => simp [eq,next,fin]
  | inr s => rcases s with ⟨p,a⟩; cases fy : f b a <;> simp [eq,next,branch,inp,add,zero,fy]

theorem run_m (P : Program n m Y Ω R) (H : ℕ) {z : W→Ω} (zm : Measurable z)
    {f : W→Input n m Y} (fm : ∀ t a,Measurable (fun w => f w t a)) (k : ℕ) :
    Measurable (fun w => run P H (z w) (f w) k) := by
  induction k with
  | zero => exact (inspect_m P H 0).comp (zm.prodMk measurable_const)
  | succ k ih => exact next_m ih zm (fm k) P H k

theorem lastRecord_m (P : Program n m Y Ω R) (H : ℕ) :
    Measurable (fun w : (Slots n m H→Option Y)×Ω => lastRecord P H w.2 w.1) := by
  let W := (Slots n m H→Option Y)×Ω
  let fin (_ : W) (s : ℕ × Option R) := s
  let err (_ : W) (_ : PublicPath n m Y × Cell n m) : ℕ × Option R := (H,none)
  have pm : Measurable (fun w : W => run P H w.2 (extend H w.1) H) := by
    apply run_m P H measurable_snd; intro t a; unfold extend
    split
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact measurable_const
  convert sumCases pm (f:=fin) (l:=err) measurable_snd measurable_const using 1
  funext w; unfold lastRecord; cases eq : run P H w.2 (extend H w.1) H <;> rfl

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
