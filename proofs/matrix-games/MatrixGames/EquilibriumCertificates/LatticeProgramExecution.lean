import MatrixGames.EquilibriumCertificates.LatticeFeedbackProgram

/-! # Pathwise agreement of the adaptive implementation with a contingent plan -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Function FiniteExperiment FiniteExperiment.Lattice
open scoped NNReal ENNReal
noncomputable section
variable {n m : ℕ}

def play (p : GamePlan n m) (b : Input n m ℤ) : ℕ → GameHistory n m → ℕ×Option (Answer n m)
  | 0,h => (h.length,none)
  | k+1,h => match p h with
    | .inl x => (h.length,some (asAnswer x))
    | .inr q => match b h.length q with
      | none => (h.length+1,none)
      | some y => play p b k (h++[(q,y)])

private def finish {Y Ω R : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace R]
    (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (b : Input n m Y) :
    ℕ→ℕ→State n m Y R→State n m Y R
  | 0,_,s => s
  | k+1,t,s => finish P H z b k (t+1) (next P H t z (b t) s)

private theorem finish_run {Y Ω R : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace R]
    (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (b : Input n m Y) (k t : ℕ) :
    finish P H z b k t (run P H z b t)=run P H z b (t+k) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [finish,←run,ih]; congr 1; omega

private theorem finish_return {Y Ω R : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace R]
    (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (b : Input n m Y) (k t : ℕ) (r : ℕ×Option R) :
    finish P H z b k t (.inl r)=.inl r := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => exact ih (t+1)

theorem play_is_run (k H : ℕ) (p : GamePlan n m) (b : Input n m ℤ) (h : GameHistory n m)
    (cut : h.length+k=H) :
    finish (planProgram H) H p b k h.length (inspect (planProgram H) H h.length p (publicPath h)) =
      .inl (play p b k h) := by
  induction k generalizing h with
  | zero =>
    simp only [Nat.add_zero] at cut
    simp [finish,inspect,planProgram,play,cut]
  | succ k ih =>
    have room : h.length<H := by omega
    rw [finish,play,inspect]
    simp only [planProgram,if_pos room,list_of_publicPath]
    cases a : p h with
    | inl x => exact finish_return .. 
    | inr q =>
      simp only [Sum.elim_inr,if_pos room,next]
      cases outcome : b h.length q with
      | none => exact finish_return ..
      | some y =>
        dsimp only
        rw [publicPath_snoc]
        simpa using ih (h++[(q,y)]) (by simp;omega)

theorem planProgram_record (H : ℕ) (p : GamePlan n m) (b : Slots n m H→Option ℤ) :
    lastRecord (planProgram H) H p b=play p (extend H b) H [] := by
  have h := play_is_run H H p (extend H b) [] (by simp)
  change finish _ H p _ H 0 (run _ H p (extend H b) 0)=_ at h
  rw [finish_run,Nat.zero_add] at h
  simp [lastRecord,h]

theorem unresolved_uses_horizon (p : GamePlan n m) (b : Input n m ℤ) (k : ℕ) (h : GameHistory n m)
    (present : ∀ t q, t<h.length+k → b t q≠none) (none : (play p b k h).2=Option.none) :
    (play p b k h).1=h.length+k := by
  induction k generalizing h with
  | zero => simp [play]
  | succ k ih =>
    rw [play] at none ⊢
    cases a : p h with
    | inl x => simp [a] at none
    | inr q =>
      cases outcome : b h.length q with
      | none => exact False.elim (present h.length q (by omega) outcome)
      | some y =>
        have b' : ∀ t a,t<(h++[(q,y)]).length+k → b t a≠Option.none := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using present
        have eq := ih (h++[(q,y)]) b' (by simpa [a,outcome] using none)
        simpa [outcome,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using eq

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
