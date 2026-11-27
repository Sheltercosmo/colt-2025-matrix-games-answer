import MatrixGames.EquilibriumCertificates.AdaptiveExperiment

/-!
# An instance-dependent upper bound from a robust recommendation

Read every cell once. If these data lie in a smaller box about a named
matrix, return its robust recommendation. Otherwise use a fresh empirical
sweep. All correctness and cost statements concern the operational oracle.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

variable {n m : ℕ} [NeZero n] [NeZero m]

private abbrev U (n m : ℕ) := sweepLength n m 1

private noncomputable def visit (k t : ℕ) : Cell n m :=
  (sweep k).cell t (0,0)

private theorem visit_slot (k : ℕ) (a : Cell n m) (v : Fin k) :
    visit k (slot k a v) = a := by
  change (if h : (slot k a v : ℕ) < sweepLength n m k then
    ((Fintype.equivFin (Cell n m × Fin k)).symm ⟨_,h⟩).1 else default) = a
  rw [dif_pos (slot k a v).isLt]
  exact congrArg Prod.fst ((Fintype.equivFin _).symm_apply_apply _)

private noncomputable def initial (h : Past) (i : Fin n) (j : Fin m) : ℝ :=
  h.2 (slot 1 (i,j) 0)

private def inside (B Z : Fin n → Fin m → ℝ) (s : ℝ) : Prop :=
  ∀ i j, |B i j - Z i j| ≤ s

private noncomputable def later (k : ℕ) (h : Past) (i : Fin n) (j : Fin m) : ℝ :=
  (∑ u : Fin k, h.2 (U n m + (slot k (i,j) u : ℕ))) / k

omit [NeZero n] [NeZero m] in
private theorem inside_m (Z : Fin n → Fin m → ℝ) (s : ℝ) :
    MeasurableSet {h | inside (initial h) Z s} := by
  unfold inside initial
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_le (by fun_prop) measurable_const

omit [NeZero n] [NeZero m] in
private theorem later_m (k : ℕ) : Measurable (later (n:=n) (m:=m) k) := by
  unfold later; fun_prop

noncomputable def screened (Z : Fin n → Fin m → ℝ) (x : Answer n m) (s : ℝ)
    (k : ℕ) : Rule n m := by
  classical
  exact {
    cell := fun t _ => if t<U n m then visit 1 t else visit k (t-U n m)
    halt := fun t h => if t=U n m then decide (inside (initial h) Z s)
      else decide (t=U n m + sweepLength n m k)
    advice := fun t h => if t=U n m then x else
      (Selector.p (later (n:=n) (m:=m) k h), Selector.q (later (n:=n) (m:=m) k h))
    cell_m := fun _ => measurable_const
    halt_m := fun t => by
      split
      · apply measurable_to_countable'
        intro b
        cases b <;> simp only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq,
          decide_eq_false_iff_not]
        · exact (inside_m Z s).compl
        · exact inside_m Z s
      · exact measurable_const
    advice_m := fun t => by
      split
      · exact measurable_const
      · exact (Selector.measurable_p.comp (later_m (n:=n) (m:=m) k)).prodMk
          (Selector.measurable_q.comp (later_m (n:=n) (m:=m) k)) }

private noncomputable def Y (offset k : ℕ) (i : Fin n) (j : Fin m) (u : Fin k)
    (ω : Tape n m) : ℝ := ω (some (offset+(slot k (i,j) u : ℕ),(i,j)))

private theorem first_data (Z : Fin n → Fin m → ℝ) (x : Answer n m) (s : ℝ) (k : ℕ)
    (ω : Tape n m) :
    initial (atStage (screened Z x s k) ω (U n m)) = fun i j => Y 0 1 i j 0 ω := by
  ext i j
  simp only [initial,atStage, history_recorded _ _ (slot 1 (i,j) 0).isLt,
    screened, if_pos (slot 1 (i,j) 0).isLt, visit_slot, Y, zero_add]

private theorem last_data (Z : Fin n → Fin m → ℝ) (x : Answer n m) (s : ℝ) (k : ℕ)
    (ω : Tape n m) :
    later k (atStage (screened Z x s k) ω (U n m+sweepLength n m k)) =
      empiricalBoard (Y (U n m) k) ω := by
  ext i j
  apply congrArg (fun z : ℝ => z / k)
  refine Finset.sum_congr rfl fun v _ => ?_
  have lt := Nat.add_lt_add_left (slot k (i,j) v).isLt (U n m)
  have ge := Nat.le_add_right (U n m) (slot k (i,j) v : ℕ)
  simp only [atStage,history_recorded _ _ lt,screened,if_neg (not_lt.mpr ge),
    Nat.add_sub_cancel_left,visit_slot,Y]

omit [NeZero n] [NeZero m] in
private theorem count_of_first (P : Rule n m) (ω : Tape n m) {T : ℕ} (h : firstStop P T ω) :
    count P ω = (T : ℝ≥0∞) := by
  classical
  have hif (t : ℕ) : (∀ j : Fin (t+1), ¬ stops P j ω) ↔ t<T := by
    constructor
    · intro all
      by_contra! neg
      exact all ⟨T,by omega⟩ h.1
    · intro lt j
      exact h.2 ⟨j,by have := j.isLt; omega⟩
  simp only [count,hif]
  rw [tsum_eq_sum (s:=Finset.range T) (fun t ht => if_neg (Finset.mem_range.mpr.mt ht))]
  rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ≥0∞)) (fun t ht => if_pos (Finset.mem_range.mp ht))]
  simp

private def accepts (Z : Fin n → Fin m → ℝ) (s : ℝ) : Set (Tape n m) :=
  {ω | inside (fun i j => Y 0 1 i j 0 ω) Z s}

omit [NeZero n] [NeZero m] in
private theorem accepts_m (Z : Fin n → Fin m → ℝ) (s : ℝ) : MeasurableSet (accepts Z s) := by
  unfold accepts inside Y
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_le (by fun_prop) measurable_const

private theorem stopping (Z : Fin n → Fin m → ℝ) (x : Answer n m) (s : ℝ) {k : ℕ} (hk : 0<k)
    (ω : Tape n m) (t : ℕ) :
    stops (screened Z x s k) t ω ↔
      (t=U n m ∧ ω ∈ accepts Z s) ∨ t=U n m+sweepLength n m k := by
  classical
  have hp : 0<sweepLength n m k := by rw [sweepLength_eq]; exact Nat.mul_pos (Nat.mul_pos (NeZero.pos n) (NeZero.pos m)) hk
  by_cases h : t=U n m
  · subst t
    have ne : U n m ≠ U n m + sweepLength n m k := by omega
    change (if U n m=U n m then decide (inside (initial _) Z s)
      else decide (U n m=U n m+sweepLength n m k)) = true ↔ _
    simp only [ite_true, first_data, decide_eq_true_eq, true_and,ne,or_false,eq_self]
    exact Iff.rfl
  · change (if t=U n m then decide (inside (initial _) Z s)
      else decide (t=U n m+sweepLength n m k)) = true ↔ _
    simp only [h,if_false,decide_eq_true_eq,false_and,false_or]


omit [NeZero n] [NeZero m] in
private theorem observations_independent {B : Fin n → Fin m → ℝ} {c : ℝ≥0}
    (E : CellLaws B c) (o k : ℕ) (i : Fin n) (j : Fin m) :
    iIndepFun (fun u ω => Y o k i j u ω - B i j) (law E) := by
  let pos : Fin k → Index n m := fun u => some ((o+(slot k (i,j) u : ℕ)),(i,j))
  have inj : pos.Injective := by
    intro x y h
    have he : o+(slot k (i,j) x : ℕ) = o+(slot k (i,j) y : ℕ) :=
      congrArg Prod.fst (Option.some.inj h)
    exact congrArg Prod.snd ((Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel he)))
  exact ((independent_coordinates E).precomp inj).comp (fun _ z => z - B i j)
    (fun _ => measurable_id.sub_const _)

omit [NeZero n] [NeZero m] in
private theorem observations_proxy {B : Fin n → Fin m → ℝ} {c : ℝ≥0}
    (E : CellLaws B c) (o k : ℕ) (i : Fin n) (j : Fin m) (u : Fin k) :
    HasSubgaussianMGF (fun ω => Y o k i j u ω - B i j) c (law E) := by
  let ix : Index n m := some (o+(slot k (i,j) u : ℕ),(i,j))
  have h : HasSubgaussianMGF (fun z => z-B i j) c ((law E).map (fun ω => ω ix)) := by
    rw [marginal_map]
    exact E.proxy (i,j)
  exact HasSubgaussianMGF.of_map (μ:=law E) (Y:=fun ω : Tape n m => ω ix)
    (X:=fun z : ℝ => z - B i j) (measurable_pi_apply ix).aemeasurable h

/-- Sum of two-sided tail bounds for the screening observations. -/
noncomputable def screenTail (n m : ℕ) (s : ℝ) (c : ℝ≥0) : ℝ :=
  (n:ℝ)*m*(2*Real.exp (-(s^2)/(2*c)))

omit [NeZero n] [NeZero m] in
private theorem tail {B : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws B c)
    {s : ℝ} (hs : 0≤s) (hc : 0<c) :
    law E (accepts B s)ᶜ ≤ ENNReal.ofReal (screenTail n m s c) := by
  let bad (a : Cell n m) := {ω | s < |Y 0 1 a.1 a.2 0 ω - B a.1 a.2|}
  have sub : (accepts B s)ᶜ ⊆ ⋃ a, bad a := by
    intro ω h
    by_contra h'
    apply h
    exact fun i j => le_of_not_gt (fun hh => h' (Set.mem_iUnion.mpr ⟨(i,j),hh⟩))
  have b (a : Cell n m) : (law E).real (bad a) ≤ 2*Real.exp (-(s^2)/(2*c)) := by
    simpa [bad] using cell_average_tail (μ:=law E) (by decide : 0<1)
      (Y 0 1 a.1 a.2) (B a.1 a.2) hs hc (observations_independent E 0 1 a.1 a.2)
      (observations_proxy E 0 1 a.1 a.2)
  have total : (law E).real (accepts B s)ᶜ ≤ screenTail n m s c := calc
    _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _a : Cell n m, 2*Real.exp (-(s^2)/(2*c)) := Finset.sum_le_sum fun a _ => b a
    _ = _ := by simp [screenTail,Cell,Nat.cast_mul,mul_assoc]
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal total

private theorem count_bound (Z : Fin n → Fin m → ℝ) (x : Answer n m) (s : ℝ)
    {k : ℕ} (hk : 0<k) (ω : Tape n m) :
    count (screened Z x s k) ω ≤ (U n m : ℝ≥0∞) +
      (accepts Z s)ᶜ.indicator (fun _ => (sweepLength n m k : ℝ≥0∞)) ω := by
  classical
  let N := U n m
  let V := sweepLength n m k
  have hh := stopping Z x s hk ω
  by_cases h : ω∈accepts Z s
  · have first : firstStop (screened Z x s k) N ω :=
      ⟨(hh N).mpr (.inl ⟨rfl,h⟩), fun j hj => by
        rcases (hh j).mp hj with ⟨e,_⟩|e <;> have := j.isLt <;> dsimp [N] at * <;> omega⟩
    rw [count_of_first _ _ first, Set.indicator_of_not_mem (show ω∉(accepts Z s)ᶜ from fun nh => nh h)]
    simp [N]
  · have first : firstStop (screened Z x s k) (N+V) ω :=
      ⟨(hh _).mpr (.inr rfl), fun j hj => by
        rcases (hh j).mp hj with ⟨_,he⟩|he
        · exact h he
        · exact (Nat.ne_of_lt j.isLt) he⟩
    rw [count_of_first _ _ first,Set.indicator_of_mem (show ω∈(accepts Z s)ᶜ from h)]
    simp [N,V]

theorem screened_expected {Z : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws Z c)
    (x : Answer n m) {s : ℝ} (hs : 0≤s) (hc : 0<c) {k : ℕ} (hk : 0<k) :
    expected (screened Z x s k) E ≤ (n*m : ℕ) +
      (n*m*k : ℕ)*ENNReal.ofReal (screenTail n m s c) := by
  apply (lintegral_mono (count_bound Z x s hk)).trans
  rw [lintegral_add_left measurable_const,lintegral_const, measure_univ, mul_one,
    lintegral_indicator (accepts_m Z s).compl, lintegral_const,Measure.restrict_apply_univ]
  simpa [U,sweepLength_eq] using add_le_add_left
    (mul_le_mul_left' (tail E hs hc) ((sweepLength n m k : ℕ):ℝ≥0∞)) ((U n m : ℕ):ℝ≥0∞)

/-- A robust output throughout the named box. -/
def Robust (Z : Fin n → Fin m → ℝ) (x : Answer n m) (ε d : ℝ) : Prop :=
  ∀ B, (∀ i j, |B i j - Z i j| ≤ d) → Good B ε x.1 x.2

theorem screened_global {Z : Fin n → Fin m → ℝ} {x : Answer n m} {ε s δ : ℝ}
    {c : ℝ≥0} (rob : Robust Z x ε (2*s)) (hs : 0≤s) (hε : 0<ε) (hδ : 0<δ) (hc : 0<c)
    {k : ℕ} (hk : 0<k)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/δ) ≤ (k:ℝ)*ε^2) :
    globallyCorrect (screened Z x s k) c ε (screenTail n m s c + δ) := by
  intro B E
  let N := U n m
  let V := sweepLength n m k
  have vpos : 0<V := by
    dsimp only [V]; rw [sweepLength_eq]; exact Nat.mul_pos (Nat.mul_pos (NeZero.pos n) (NeZero.pos m)) hk
  refine ⟨Filter.Eventually.of_forall (fun ω => ⟨N+V,(stopping Z x s hk ω _).mpr (.inr rfl)⟩),?_⟩
  let laterBad := {ω | ¬Good B ε (Selector.p (empiricalBoard (Y N k) ω))
                               (Selector.q (empiricalBoard (Y N k) ω))}
  have fail : law E laterBad ≤ ENNReal.ofReal δ := by
    have bound := empirical_solver_confidence hk B (Y N k) hε hδ hc (by simpa using budget)
      (observations_independent E N k) (observations_proxy E N k)
    simpa only [laterBad,measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal bound
  have sub : error (screened Z x s k) B ε ⊆ (accepts B s)ᶜ ∪ laterBad := by
    rintro ω ⟨t,⟨ht,_⟩,bad⟩
    rcases (stopping Z x s hk ω t).mp ht with ⟨h,pass⟩|h
    · left
      intro close
      subst t
      have adv : (screened Z x s k).advice (U n m) (atStage (screened Z x s k) ω (U n m)) = x := by
        exact if_pos rfl
      rw [adv] at bad
      apply bad (rob B ?_)
      intro i j
      let y := Y 0 1 i j 0 ω
      have h1 : |y-B i j| ≤ s := close i j
      have h2 : |y-Z i j| ≤ s := pass i j
      linarith [abs_sub_le (B i j) y (Z i j), abs_sub_comm (B i j) y]
    · right
      subst t
      have neq : U n m+sweepLength n m k ≠ U n m := by change N+V ≠ N; omega
      change ¬ Good B ε ((if U n m+sweepLength n m k=U n m then x else _):Answer n m).1
        ((if U n m+sweepLength n m k=U n m then x else _):Answer n m).2 at bad
      rw [if_neg neq,last_data] at bad
      exact bad
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  have htail : 0≤screenTail n m s c := by unfold screenTail; positivity
  rw [ENNReal.ofReal_add htail hδ.le]
  exact add_le_add (tail E hs hc) fail

/-- The operational pointwise optimum is small when a large box has a common
answer. The first summand pays for one sample in every cell. -/
theorem pointwise_le_screened {Z : Fin n → Fin m → ℝ} {x : Answer n m} {ε s δ : ℝ}
    {c : ℝ≥0} (rob : Robust Z x ε (2*s)) (hs : 0≤s) (hε : 0<ε) (hδ : 0<δ) (hc : 0<c)
    {k : ℕ} (hk : 0<k) (budget : 8*(c:ℝ)*Real.log (2*n*m/δ) ≤ (k:ℝ)*ε^2) :
    pointwise Z c ε (screenTail n m s c + δ) ≤ (n*m : ℕ) +
      (n*m*k : ℕ)*ENNReal.ofReal (screenTail n m s c) :=
  pointwise_le (screened_global rob hs hε hδ hc hk budget)
    (fun E => screened_expected E x hs hc hk)


/-- The target matrix has payoff zero at (0,0), a row gap 4s and a column
gap 4s. Perturbing each entry by at most 2s preserves that pure saddle. -/
def separated (s : ℝ) (i j : Fin 2) : ℝ :=
  (if j=0 then 0 else 4*s) - (if i=0 then 0 else 4*s)

private def pure0 (i : Fin 2) : ℝ := if i=0 then 1 else 0

private theorem separated_robust (s : ℝ) {ε : ℝ} (hε : 0≤ε) :
    Robust (separated s) (pure0,pure0) ε (2*s) := by
  intro B hB
  have hb (i j : Fin 2) := abs_le.mp (hB i j)
  have rows (i : Fin 2) : B i 0 ≤ B 0 0 := by
    by_cases hi : i=0
    · simp [hi]
    · have h1 := (hb i 0).2
      have h2 := (hb 0 0).1
      simp [separated,hi] at h1 h2
      linarith
  have cols (j : Fin 2) : B 0 0 ≤ B 0 j := by
    by_cases hj : j=0
    · simp [hj]
    · have h1 := (hb 0 0).2
      have h2 := (hb 0 j).1
      simp [separated,hj] at h1 h2
      linarith
  have hs : IsStrategy pure0 := by
    refine ⟨fun i => by dsimp [pure0]; split <;> norm_num,?_⟩
    simp [pure0]
  refine ⟨hs,hs,fun i => ?_,fun j => ?_⟩
  · simp [baseline,rowPay,pure0] 
    linarith [rows i]
  · simp [baseline,rowPay,colPay,pure0]
    linarith [cols j]

omit [NeZero n] [NeZero m] in
theorem pointwise_mono_error (Z : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε : ℝ)
    {δ δ' : ℝ} (hδ : δ≤δ') : pointwise Z c ε δ' ≤ pointwise Z c ε δ := by
  refine le_iInf fun P => ?_
  have valid : globallyCorrect P.1 c ε δ' := fun B E =>
    ⟨(P.2 B E).1,((P.2 B E).2).trans (ENNReal.ofReal_le_ofReal hδ)⟩
  exact iInf_le (fun Q : {Q : Rule n m // globallyCorrect Q c ε δ'} =>
    ⨆ E : CellLaws Z c, expected Q.1 E) ⟨P.1,valid⟩

/-- A fixed-confidence pointwise bound on an explicit family. The radius s is a
payoff parameter. As it grows, the failure of the preliminary screen is charged
only exponentially often, uniformly over the actual cell laws at that target. -/
theorem separated_pointwise {ε δ s : ℝ} {c : ℝ≥0} {k : ℕ}
    (hε : 0<ε) (hδ : 0<δ) (hs : 0≤s) (hc : 0<c) (hk : 0<k)
    (conf : screenTail 2 2 s c ≤ δ/2)
    (budget : 8*(c:ℝ)*Real.log (16/δ) ≤ (k:ℝ)*ε^2) :
    pointwise (separated s) c ε δ ≤ 4 + (4*k : ℕ)*ENNReal.ofReal (screenTail 2 2 s c) := by
  apply (pointwise_mono_error _ _ _ (show screenTail 2 2 s c+δ/2 ≤ δ by linarith)).trans
  have hu := pointwise_le_screened (separated_robust s hε.le) hs hε (half_pos hδ) hc hk
    (show 8*(c:ℝ)*Real.log (2*(2:ℝ)*2/(δ/2)) ≤ (k:ℝ)*ε^2 by
      rw [show 2*(2:ℝ)*2/(δ/2)=16/δ by ring]; exact budget)
  norm_num at hu ⊢
  exact hu

/-- Deterministic sweep schedule and observations used by bounded wrappers. -/
noncomputable abbrev sweepVisit := @visit
alias sweepVisit_slot := visit_slot
noncomputable abbrev offsetSample := @Y
alias offsetSample_independent := observations_independent
alias offsetSample_proxy := observations_proxy
alias count_eq_firstStop := count_of_first

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
