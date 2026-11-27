import MatrixGames.EquilibriumCertificates.FiniteFeedbackMeasurability
import MatrixGames.EquilibriumCertificates.BoundedHorizonApproximation

/-! # Compiling an original adaptive rule into a binned program

At every retained bin the hidden seed reconstructs the real observation
inside that bin. Before overflow, the compiled program executes the same
queries and returns the same report as the original rule on the reconstructed
real tape. The comparison is pathwise and includes horizon deferral. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m H : ℕ} {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]

structure Reconstruction (n m : ℕ) (Y Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace Y] where
  seed : Ω→ℝ
  seed_m : Measurable seed
  read : ℕ→ Ω × (Cell n m × Y) → ℝ
  read_m : ∀ t, Measurable (read t)

def decodePast (D : Reconstruction n m Y Ω) (z : Ω) (b : PublicPath n m Y) : Past :=
  (D.seed z,fun t => (b t).elim 0 (fun ay => D.read t (z,ay)))

theorem decodePast_m (D : Reconstruction n m Y Ω) :
    Measurable (fun x : Ω × PublicPath n m Y => decodePast D x.1 x.2) := by
  apply (D.seed_m.comp measurable_fst).prodMk
  apply measurable_pi_lambda; intro t
  have mm := optionCases ((measurable_pi_apply t).comp measurable_snd :
    Measurable (fun w : Ω × PublicPath n m Y => w.2 t))
    (f:=fun _ => (0:ℝ)) (l:=fun w s => D.read t (w.1,s)) measurable_const
    ((D.read_m t).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  convert mm using 1; funext x; cases e : x.2 t <;> simp [decodePast,e]

def compile (P : Rule n m) (D : Reconstruction n m Y Ω) : Program n m Y Ω (Answer n m) where
  choose t w := let past := decodePast D w.1 w.2
    if P.halt t past then .inl (some (P.advice t past)) else .inr (P.cell t past)
  choose_m t := (measurable_inl.comp (some_m.comp ((P.advice_m t).comp (decodePast_m D)))).ite
    (((P.halt_m t).comp (decodePast_m D)) (measurableSet_singleton true))
    (measurable_inr.comp ((P.cell_m t).comp (decodePast_m D)))

private theorem read_update (D : Reconstruction n m Y Ω) (z : Ω) (path : PublicPath n m Y)
    (s : ℕ) (a : Cell n m) (y : Y) :
    decodePast D z (update path s (some (a,y))) =
      appendObservation s (decodePast D z path) (D.read s (z,a,y)) := by
  unfold decodePast appendObservation; congr 1
  funext j; by_cases eq : j=s
  · subst j; simp
  · simp [update_of_ne eq]

private theorem elapsed_le (P : Rule n m) (w : Tape n m) (t : ℕ)
    (nostop : ∀ j : Fin t,¬stops P j w) : (t:ℝ≥0∞)≤count P w := by
  unfold count; refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range t))
  calc _ = ∑ _s ∈ Finset.range t, (1:ℝ≥0∞) := by simp
       _ ≤ _ := Finset.sum_le_sum fun s hs => by
         have h : ∀ j : Fin (s+1),¬stops P j w := fun j => nostop ⟨j.val,by have := Finset.mem_range.mp hs; omega⟩
         rw [if_pos h]

def overflow (P : Rule n m) (H : ℕ) (w : Tape n m) (b : Slots n m H→Option Y) : Prop :=
  ∃ t : Fin H,b (t,P.cell t.val (atStage P w t.val))=none

/-- The finite program's direct returns are genuine first stops. A deferral
requires a long run or an overflow on a cell queried by the original rule. -/
theorem compile_path (P : Rule n m) (D : Reconstruction n m Y Ω) (H : ℕ) (z : Ω)
    (w : Tape n m) (b : Slots n m H→Option Y) (seed : D.seed z=w none)
    (agrees : ∀ t a y, b (t,a)=some y → D.read t.val (z,a,y)= w (some (t.val,a))) :
    let out := lastRecord (compile P D) H z b
    (out.1:ℝ≥0∞) ≤ count P w ∧
      (∀ x, out.2=some x → firstStop P out.1 w ∧ x=P.advice out.1 (atStage P w out.1)) ∧
      (out.2=none → (H:ℝ≥0∞)≤count P w ∨ overflow P H w b) := by
  let ok (u : ℕ) (x : Option (Answer n m)) : Prop :=
    (u:ℝ≥0∞)≤count P w ∧ (∀ a,x=some a → firstStop P u w ∧ a=P.advice u (atStage P w u)) ∧
    (x=none → (H:ℝ≥0∞)≤count P w ∨ overflow P H w b)
  let live (t : ℕ) (path : PublicPath n m Y) (a : Cell n m) : Prop :=
    decodePast D z path=atStage P w t ∧ a=P.cell t (atStage P w t) ∧ t<H ∧ ∀ j≤t,¬stops P j w
  let inv (t : ℕ) (s : State n m Y (Answer n m)) : Prop :=
    match s with | .inl (u,x) => ok u x | .inr (path,a) => live t path a
  have inspect_ok (t : ℕ) (le : t≤H) (path : PublicPath n m Y) (past : decodePast D z path=atStage P w t)
      (older : ∀ j : Fin t, ¬stops P j w) : inv t (inspect (compile P D) H t z path) := by
    have pay := elapsed_le P w t older
    unfold inspect; simp only [compile,past]
    by_cases stop : stops P t w
    · change P.halt t (atStage P w t)=true at stop; rw [if_pos stop]
      exact ⟨pay,fun a same => ⟨⟨stop,older⟩,(Option.some.inj same).symm⟩,fun e => by contradiction⟩
    · have e : ¬P.halt t (atStage P w t)=true := stop
      simp only [if_neg e]
      change inv t (if t<H then .inr (path,P.cell t (atStage P w t)) else .inl (t,none))
      by_cases room : t<H
      · rw [if_pos room]; refine ⟨past,rfl,room,?_⟩
        intro j jle; rcases jle.eq_or_lt with eq|lt
        · simpa only [eq] using stop
        · exact older ⟨j,lt⟩
      · rw [if_neg room]; have ht : t=H := by omega
        exact ⟨pay,fun _ s => by contradiction,fun _ => Or.inl (ht ▸ pay)⟩
  have inductionStep (t : ℕ) : inv t (run (compile P D) H z (extend H b) t) := by
    induction t with
    | zero =>
      apply inspect_ok 0 (Nat.zero_le _)
      · exact Prod.ext seed rfl
      · intro j; exact Fin.elim0 j
    | succ t ih =>
      rw [run]
      cases eq : run (compile P D) H z (extend H b) t with
      | inl s => rw [eq] at ih; rcases s with ⟨u,r⟩; exact ih
      | inr s =>
        rw [eq] at ih; rcases s with ⟨path,a⟩
        rcases ih with ⟨past,key,room,nostop⟩
        have older : ∀ j : Fin (t+1),¬stops P j w := fun j => nostop j (Nat.le_of_lt_succ j.isLt)
        simp only [next,extend,dif_pos room]
        cases bin : b (⟨t,room⟩,a) with
        | none =>
          refine ⟨elapsed_le P w _ older,fun _ e => by contradiction,fun _ => Or.inr ⟨⟨t,room⟩,?_⟩⟩
          rwa [←key]
        | some y =>
          apply inspect_ok (t+1) (Nat.succ_le_of_lt room) _ _ older
          rw [read_update,past,agrees _ a y bin,key]; rfl
  have terminal := inductionStep H
  rw [bounded_terminal] at terminal
  rcases d : lastRecord (compile P D) H z b with ⟨u,r⟩
  rw [d] at terminal; exact terminal

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
