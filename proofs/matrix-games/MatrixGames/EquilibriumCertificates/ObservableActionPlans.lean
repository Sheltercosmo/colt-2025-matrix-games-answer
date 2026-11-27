import MatrixGames.EquilibriumCertificates.AdaptiveVisitConcentration

/-! # Compiling a measurable choice from the full preceding action record -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Set
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- An action plan receives the earlier chosen cells along with the scalar
observations. The compiler reconstructs those cells from the rule itself. -/
structure ActionPlan (n m : ℕ) where
  next : ℕ → (ℕ → Cell n m) → Past → Cell n m
  next_m : ∀ t,Measurable (Function.uncurry (next t))

namespace ActionPlan
variable (G : ActionPlan n m)

def chosen (t : ℕ) (h : Past) : Cell n m :=
  G.next t (fun j => if _lt : j<t then chosen j (pastPrefix j h) else (0,0)) h
termination_by t

theorem measurable_chosen (t : ℕ) : Measurable (chosen G t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have eq : chosen G t = fun h => G.next t (fun j => if _lt : j<t then chosen G j (pastPrefix j h) else (0,0)) h := by
      funext h; rw [chosen]
    rw [eq]
    apply (G.next_m t).comp (Measurable.prodMk (f:=fun h j => if _lt : j<t then chosen G j (pastPrefix j h) else (0,0)) _ measurable_id)
    apply measurable_pi_lambda; intro j
    by_cases lt : j<t
    · simp only [dif_pos lt]; exact (ih j lt).comp (measurable_pastPrefix _)
    · simp only [dif_neg lt]; exact measurable_const

def compile (base : Rule n m) : Rule n m := {base with cell := chosen G,cell_m := measurable_chosen G}

def recorded (P : Rule n m) (t : ℕ) (h : Past) (j : ℕ) : Cell n m :=
  if j<t then P.cell j (pastPrefix j h) else (0,0)

theorem compile_cell (base : Rule n m) (t : ℕ) (h : Past) :
    (compile G base).cell t h=G.next t (recorded (compile G base) t h) h := by
  change chosen G t h=_
  rw [chosen]; rfl

theorem measurable_recorded (P : Rule n m) (t : ℕ) : Measurable (recorded P t) := by
  apply measurable_pi_lambda; intro j; unfold recorded; split
  · exact (P.cell_m _).comp (measurable_pastPrefix _)
  · exact measurable_const

theorem recorded_at (P : Rule n m) (ω : Tape n m) {j t : ℕ} (lt : j<t) :
    recorded P t (atStage P ω t) j=P.cell j (atStage P ω j) := by
  simp only [recorded,if_pos lt,stage_prefix P ω lt.le]

end ActionPlan
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
