import MatrixGames.EquilibriumCertificates.FiniteChannelRealization

/-! # Public histories and a finite, hidden-randomness query program

A program sees its hidden parameter and the sequence of queried cells and
in-window symbols. An overflow defers immediately. At the announced horizon
a query is replaced by deferral, while a direct report is still allowed. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal
noncomputable section
variable {n m H : ℕ} {Ω Y R : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace R]
/-- The disjoint union sigma-algebra, with the single extra point for deferral. -/
instance optionSpace (X : Type*) [MeasurableSpace X] : MeasurableSpace (Option X) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0} X) inferInstance

@[fun_prop] theorem some_m {X : Type*} [MeasurableSpace X] : Measurable (@Option.some X) := by
  intro s hs; rcases hs with ⟨v,hv,rfl⟩
  exact measurable_inl hv

theorem optionMap_m {X : Type*} [MeasurableSpace X] :
    Measurable (Equiv.optionEquivSumPUnit.{0} X) := comap_measurable _

abbrev PublicPath (n m : ℕ) (Y : Type*) := ℕ → Option (Cell n m × Y)

structure Program (n m : ℕ) (Y Ω R : Type*) [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace R] where
  choose : ℕ → Ω × PublicPath n m Y → Option R ⊕ Cell n m
  choose_m : ∀ t, Measurable (choose t)

abbrev State (n m : ℕ) (Y R : Type*) := (ℕ × Option R) ⊕ (PublicPath n m Y × Cell n m)
abbrev Input (n m : ℕ) (Y : Type*) := ℕ → Cell n m → Option Y

def inspect (P : Program n m Y Ω R) (H t : ℕ) (z : Ω) (p : PublicPath n m Y) : State n m Y R :=
  match P.choose t (z,p) with
  | .inl x => .inl (t,x)
  | .inr a => if t<H then .inr (p,a) else .inl (t,none)

def next (P : Program n m Y Ω R) (H t : ℕ) (z : Ω) (f : Cell n m→Option Y) :
    State n m Y R → State n m Y R
  | .inl s => .inl s
  | .inr (path,a) => match f a with
    | none => .inl (t+1,none)
    | some y => inspect P H (t+1) z (update path t (some (a,y)))

def run (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (f : Input n m Y) : ℕ→State n m Y R
  | 0 => inspect P H 0 z (fun _ => none)
  | t+1 => next P H t z (f t) (run P H z f t)

def extend (H : ℕ) (b : Slots n m H→Option Y) : Input n m Y :=
  fun t a => if ht : t<H then b (⟨t,ht⟩,a) else none

def lastRecord (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (bins : Slots n m H→Option Y) : ℕ×Option R :=
  match run P H z (extend H bins) H with
  | .inl s => s
  | .inr _ => (H,none)

theorem active_before (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (f : Input n m Y) {t : ℕ}
    {s : PublicPath n m Y×Cell n m} (a : run P H z f t=.inr s) : t<H := by
  cases t with
  | zero =>
    simp only [run,inspect] at a; split at a <;> try contradiction
    split at a <;> simp_all
  | succ t =>
    simp only [run,next] at a
    split at a <;> try contradiction
    split at a <;> try contradiction
    unfold inspect at a; split at a <;> try contradiction
    split at a <;> simp_all

theorem terminal_absorbs (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (f : Input n m Y)
    {t u : ℕ} (le : t≤u) {s : ℕ×Option R} (st : run P H z f t=.inl s) :
    run P H z f u=.inl s := by
  induction u,le using Nat.le_induction with
  | base => exact st
  | succ u _ ih => simp only [run,ih,next]

theorem bounded_terminal (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (bins : Slots n m H→Option Y) :
    run P H z (extend H bins) H = .inl (lastRecord P H z bins) := by
  unfold lastRecord; split
  · assumption
  · rename_i s e; exact False.elim ((Nat.lt_irrefl H) (active_before P H z _ e))

theorem terminal_time (P : Program n m Y Ω R) (H : ℕ) (z : Ω) (f : Input n m Y) (t : ℕ)
    {u : ℕ} {x : Option R} (h : run P H z f t=.inl (u,x)) : u≤t ∧ run P H z f u=.inl (u,x) := by
  induction t with
  | zero =>
    have eq : u=0 := by
      simp only [run,inspect] at h; split at h
      · cases h; rfl
      · split at h <;> first | contradiction | cases h; rfl
    subst u; exact ⟨le_rfl,h⟩
  | succ t ih =>
    cases old : run P H z f t with
    | inl s =>
      have now : run P H z f (t+1)=.inl s := by simp [run,old,next]
      have se := Sum.inl.inj (now.symm.trans h)
      obtain rfl := se; exact ⟨(ih old).1.trans (Nat.le_succ _),(ih old).2⟩
    | inr s =>
      have eq : u=t+1 := by
        simp only [run,old,next] at h
        split at h
        · cases h; rfl
        · unfold inspect at h; split at h
          · cases h; rfl
          · split at h <;> first | contradiction | cases h; rfl
      subst u; exact ⟨le_rfl,h⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
