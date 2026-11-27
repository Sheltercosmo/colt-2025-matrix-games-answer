import MatrixGames.EquilibriumCertificates.FiniteBehavioralTrees
import MatrixGames.EquilibriumCertificates.FiniteFeedbackProgram

/-! A single finite public table for the actual private finite-feedback program. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Function Set Behavioral ReportLottery
noncomputable section
variable {Ω Y Q R : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace R] [MeasurableSpace Q]
variable {n m N : ℕ}

def kindOf : Option R ⊕ Q → Kind Q
  | .inl none => .inl false
  | .inl (some _) => .inl true
  | .inr q => .inr q

def offerOf (r₀ : R) : Option R ⊕ Q → R
  | .inl (some r) => r
  | _ => r₀

private theorem kind_m : Measurable (kindOf (Q:=Q) (R:=R)) := by
  let a : R⊕PUnit → Kind Q := Sum.elim (fun _ => .inl true) (fun _ => .inl false)
  have ma : Measurable a := measurable_const.sumElim measurable_const
  convert (ma.comp optionMap_m).sumElim (measurable_inr (α:=Bool) (β:=Q)) using 1
  funext z; rcases z with (o|q)
  · cases o <;> rfl
  · rfl

private theorem offer_m (r₀ : R) : Measurable (offerOf (Q:=Q) r₀) := by
  let f : R⊕PUnit → R := Sum.elim id (fun _ => r₀)
  have mf : Measurable f := measurable_id.sumElim measurable_const
  convert (mf.comp optionMap_m).sumElim (show Measurable (fun _ : Q => r₀) from measurable_const) using 1
  funext z; rcases z with (o|q)
  · cases o <;> rfl
  · rfl

def privateNode (P : Program n m Y Ω (Report n m)) (t : ℕ) (h : PublicPath n m Y) :
    PrivateNode Ω (Cell n m) n m where
  kind z := kindOf (P.choose t (z,h))
  offer z := offerOf (0 : Report n m) (P.choose t (z,h))
  measurable_fiber k := by
    apply (kind_m.comp ((P.choose_m t).comp (measurable_id.prodMk measurable_const)))
    rcases k with (b|a)
    · simpa only [Set.image_singleton] using (measurableSet_singleton b).inl_image (β:=Cell n m)
    · simpa only [Set.image_singleton] using (measurableSet_singleton a).inr_image (α:=Bool)
  offer_m := (offer_m _).comp ((P.choose_m t).comp (measurable_id.prodMk measurable_const))

def asTree (P : Program n m Y Ω (Report n m)) :
    (k t : ℕ) → PublicPath n m Y → Hidden Ω (Cell n m) Y n m k
  | 0,t,h => .leaf (privateNode P t h)
  | k+1,t,h => .step (privateNode P t h)
      (fun q y => asTree P k (t+1) (update h t (some (q,y))))

private theorem remaining (P : Program n m Y Ω (Report n m)) (H : ℕ) (f : Input n m Y) (z : Ω) :
    ∀ k t (h : PublicPath n m Y), t+k=H →
      run P H z f t=inspect P H t z h →
      run P H z f H=.inl (result f z (asTree P k t h) t) := by
  intro k; induction k with
  | zero =>
    intro t h eq reach
    have th : t=H := by omega
    subst t
    rw [reach]
    cases s : P.choose H (z,h) with
    | inl o => cases o <;> simp [asTree,result,finish,privateNode,kindOf,offerOf,inspect,s]
    | inr q => simp [asTree,result,finish,privateNode,kindOf,offerOf,inspect,s]
  | succ k ih =>
    intro t h eq reach
    have th : t<H := by omega
    cases s : P.choose t (z,h) with
    | inl o =>
      have now : run P H z f t=.inl (t,o) := by rw [reach]; simp [inspect,s]
      rw [terminal_absorbs P H z f th.le now]
      cases o <;> simp [asTree,result,finish,privateNode,kindOf,offerOf,s]
    | inr q =>
      have now : run P H z f t=.inr (h,q) := by rw [reach]; simp [inspect,s,th]
      cases b : f t q with
      | none =>
        have nextStop : run P H z f (t+1)=.inl (t+1,none) := by simp [run,now,next,b]
        rw [terminal_absorbs P H z f (by omega) nextStop]
        simp [asTree,result,finish,privateNode,kindOf,s,b]
      | some y =>
        have child : run P H z f (t+1)=inspect P H (t+1) z (update h t (some (q,y))) := by simp [run,now,next,b]
        rw [ih (t+1) _ (by omega) child]
        simp [asTree,result,finish,privateNode,kindOf,s,b]

theorem actual_record (P : Program n m Y Ω (Report n m)) (H : ℕ) (z : Ω)
    (b : Slots n m H → Option Y) :
    result (extend H b) z (asTree P H 0 (fun _ => none)) 0 = lastRecord P H z b := by
  apply Sum.inl.inj (β:=PublicPath n m Y×Cell n m)
  exact (remaining P H (extend H b) z H 0 _ (by omega) rfl).symm.trans (bounded_terminal P H z b)

/-- Eliminate the private seed once, before observing any input bins.
The table reproduces stopping time and fallback metadata, and its error on
each real board differs by at most γ, for every fixed input table. -/
theorem public_feedback_table (P : Program n m Y Ω (Report n m)) (H : ℕ) (μ : ProbabilityMeasure Ω)
    {ε γ : ℝ} (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ) :
    ∃ T : Public (Cell n m) Y n m N H, ∀ (b : Slots n m H → Option Y) (p : Probe n m),
      |probability (extend H b) p ε T 0 -
        (μ:Measure Ω).real {z | test p ε (lastRecord P H z b).1 (lastRecord P H z b).2}| ≤ budget p γ := by
  let D := asTree P H 0 (fun _ => none)
  refine ⟨makeTree he hg hN D μ,fun b p => ?_⟩
  simpa only [D,actual_record] using tree_comparison he hg hN p (extend H b) D μ 0

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
