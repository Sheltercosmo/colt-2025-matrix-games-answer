import MatrixGames.EquilibriumCertificates.UniformSampling
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Adaptive observations of one matrix

Each stage uses a measurable function of the private seed and the observed
payoffs. The initial seed and the countably many potential observations have
a product probability law. Each queried cell supplies one fresh sample.
Only the part of the recursive history through the first stop is used.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

abbrev Cell (n m : ℕ) := Fin n × Fin m
abbrev Index (n m : ℕ) := Option (ℕ × Cell n m)
abbrev Tape (n m : ℕ) := Index n m → ℝ
abbrev Answer (n m : ℕ) := (Fin n → ℝ) × (Fin m → ℝ)
abbrev Past := ℝ × (ℕ → ℝ)

variable {n m : ℕ}

structure CellLaws (A : Fin n → Fin m → ℝ) (c : ℝ≥0) where
  marginal : Cell n m → Measure ℝ
  probability : ∀ a, IsProbabilityMeasure (marginal a)
  mean : ∀ a, (∫ z, z ∂marginal a) = A a.1 a.2
  proxy : ∀ a, HasSubgaussianMGF (fun z => z - A a.1 a.2) c (marginal a)

variable {A : Fin n → Fin m → ℝ} {c : ℝ≥0}

noncomputable def distribution (E : CellLaws A c) : Index n m → Measure ℝ
  | none => volume.restrict (Set.Ioc (0:ℝ) 1)
  | some (_,a) => E.marginal a

instance (E : CellLaws A c) (u : Index n m) : IsProbabilityMeasure (distribution E u) := by
  cases u with
  | none => constructor; simp [distribution]
  | some x => exact E.probability x.2

noncomputable def law (E : CellLaws A c) : Measure (Tape n m) :=
  Measure.infinitePi (distribution E)

instance (E : CellLaws A c) : IsProbabilityMeasure (law E) := by
  unfold law
  infer_instance

theorem marginal_map (E : CellLaws A c) (i : Index n m) :
    (law E).map (fun ω => ω i) = distribution E i := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have hset : (fun ω : Tape n m => ω i) ⁻¹' s = Set.pi ({i} : Set (Index n m))
      (fun _ => s) := by ext ω; simp [Set.mem_pi]
  rw [hset, law, ← Finset.coe_singleton, Measure.infinitePi_pi _ (fun _ _ => hs)]
  simp

theorem independent_coordinates (E : CellLaws A c) :
    iIndepFun (fun (i : Index n m) (ω : Tape n m) => ω i) (law E) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  have hset : (⋂ i ∈ S, (fun ω : Tape n m => ω i) ⁻¹' s i) = Set.pi (↑S) s := by
    ext ω; simp [Set.mem_pi]
  rw [hset, law, Measure.infinitePi_pi _ hs]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← marginal_map E i, Measure.map_apply (measurable_pi_apply i) (hs i hi)]
  rfl

/-- Query choice, decision to stop, and recommended pair, at each observed history. -/
structure Rule (n m : ℕ) where
  cell : ℕ → Past → Cell n m
  halt : ℕ → Past → Bool
  advice : ℕ → Past → Answer n m
  cell_m : ∀ t, Measurable (cell t)
  halt_m : ∀ t, Measurable (halt t)
  advice_m : ∀ t, Measurable (advice t)

noncomputable def history (P : Rule n m) (ω : Tape n m) : ℕ → (ℕ → ℝ)
  | 0 => fun _ => 0
  | t+1 =>
    let h := history P ω t
    Function.update h t (ω (some (t, P.cell t (ω none,h))))

noncomputable def atStage (P : Rule n m) (ω : Tape n m) (t : ℕ) : Past := (ω none, history P ω t)

theorem measurable_history (P : Rule n m) (t : ℕ) : Measurable (fun ω => history P ω t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hstage := (measurable_pi_apply (none : Index n m)).prodMk ih
    have hcell := (P.cell_m t).comp hstage
    have hev : Measurable (fun x : Tape n m × Cell n m => x.1 (some (t,x.2))) :=
      measurable_from_prod_countable fun a => measurable_pi_apply (some (t,a))
    have hy := hev.comp (measurable_id.prodMk hcell)
    apply measurable_pi_lambda
    intro j
    by_cases hj : j=t
    · subst j
      simpa [history] using hy
    · simpa [history,Function.update_of_ne hj] using ih.eval (a:=j)

theorem measurable_atStage (P : Rule n m) (t : ℕ) :
    Measurable (fun ω => atStage P ω t) :=
  (measurable_pi_apply _).prodMk (measurable_history P t)

def stops (P : Rule n m) (t : ℕ) (ω : Tape n m) : Prop := P.halt t (atStage P ω t) = true

def firstStop (P : Rule n m) (t : ℕ) (ω : Tape n m) : Prop :=
  stops P t ω ∧ ∀ j : Fin t, ¬ stops P j ω

noncomputable def count (P : Rule n m) (ω : Tape n m) : ℝ≥0∞ := by
  classical
  exact ∑' t : ℕ, if ∀ j : Fin (t+1), ¬ stops P j ω then 1 else 0

theorem stops_measurable (P : Rule n m) (t : ℕ) : MeasurableSet {ω | stops P t ω} :=
  ((P.halt_m t).comp (measurable_atStage P t)) (measurableSet_singleton true)

theorem measurable_count (P : Rule n m) : Measurable (count P) := by
  classical
  apply Measurable.ennreal_tsum
  intro t
  have h : MeasurableSet {ω | ∀ j : Fin (t+1), ¬ stops P j ω} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => (stops_measurable P j).compl
  exact measurable_const.ite h measurable_const

noncomputable def expected (P : Rule n m) (E : CellLaws A c) : ℝ≥0∞ :=
  ∫⁻ ω, count P ω ∂law E

/-- A direct error is a bad recommendation made at the first stopping time. -/
def error (P : Rule n m) (A : Fin n → Fin m → ℝ) (ε : ℝ) : Set (Tape n m) :=
  {ω | ∃ t, firstStop P t ω ∧
    ¬ Good A ε (P.advice t (atStage P ω t)).1 (P.advice t (atStage P ω t)).2}

def globallyCorrect (P : Rule n m) (c : ℝ≥0) (ε δ : ℝ) : Prop :=
  ∀ (B : Fin n → Fin m → ℝ) (E : CellLaws B c),
    (∀ᵐ ω ∂law E, ∃ t, stops P t ω) ∧ (law E) (error P B ε) ≤ ENNReal.ofReal δ

noncomputable def pointwise (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ P : {P : Rule n m // globallyCorrect P c ε δ}, ⨆ E : CellLaws A c, expected P.1 E

theorem pointwise_le {P : Rule n m} {ε δ : ℝ} (h : globallyCorrect P c ε δ)
    {B : ℝ≥0∞} (hB : ∀ E : CellLaws A c, expected P E ≤ B) :
    pointwise A c ε δ ≤ B :=
  (iInf_le _ ⟨P,h⟩).trans (iSup_le hB)


/-- A committed observation appears at exactly its past time coordinate. -/
theorem history_recorded (P : Rule n m) (ω : Tape n m) {s t : ℕ} (hst : s<t) :
    history P ω t s = ω (some (s,P.cell s (atStage P ω s))) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : s=t
    · subst s; simp [history,atStage]
    · simpa [history, Function.update_of_ne eq] using ih (by omega)

/-- Number of queries in a sweep taking k observations of every cell. -/
abbrev sweepLength (n m k : ℕ) := Fintype.card (Cell n m × Fin k)

theorem sweepLength_eq (n m k : ℕ) : sweepLength n m k = n*m*k := by
  simp [sweepLength, Cell]

noncomputable def slot (k : ℕ) (a : Cell n m) (u : Fin k) : Fin (sweepLength n m k) :=
  Fintype.equivFin _ (a,u)

private noncomputable def sweepCell [NeZero n] [NeZero m] (k t : ℕ) : Cell n m :=
  if ht : t < sweepLength n m k then
    ((Fintype.equivFin (Cell n m × Fin k)).symm ⟨t,ht⟩).1 else default

private theorem sweepCell_slot [NeZero n] [NeZero m] (k : ℕ) (a : Cell n m) (u : Fin k) :
    sweepCell k (slot k a u) = a := by
  rw [sweepCell,dif_pos (slot k a u).isLt]
  exact congrArg Prod.fst ((Fintype.equivFin _).symm_apply_apply (a,u))

noncomputable def boardFromPast (k : ℕ) (h : Past) (i : Fin n) (j : Fin m) : ℝ :=
  (∑ u : Fin k, h.2 (slot k (i,j) u)) / k

private theorem measurable_board (k : ℕ) :
    Measurable (boardFromPast (n:=n) (m:=m) k) := by
  unfold boardFromPast
  fun_prop

/-- An executable query schedule with a measurable empirical saddle recommendation. -/
noncomputable def sweep [NeZero n] [NeZero m] (k : ℕ) : Rule n m where
  cell t := fun _ => sweepCell k t
  halt t := fun _ => decide (t = sweepLength n m k)
  advice _ h := (Selector.p (boardFromPast (n:=n) (m:=m) k h),
    Selector.q (boardFromPast (n:=n) (m:=m) k h))
  cell_m _ := measurable_const
  halt_m _ := measurable_const
  advice_m _ := (Selector.measurable_p.comp (measurable_board (n:=n) (m:=m) k)).prodMk
    (Selector.measurable_q.comp (measurable_board (n:=n) (m:=m) k))

variable [NeZero n] [NeZero m]

@[simp] theorem sweep_stops (k t : ℕ) (ω : Tape n m) :
    stops (sweep k) t ω ↔ t = sweepLength n m k := by simp [stops,sweep]

theorem sweep_count (k : ℕ) (ω : Tape n m) :
    count (sweep k) ω = (sweepLength n m k : ℕ) := by
  classical
  let N := sweepLength n m k
  have halive (t : ℕ) : (∀ j : Fin (t+1), ¬stops (sweep k) j ω) ↔ t<N := by
    simp only [sweep_stops]
    constructor
    · intro h
      by_contra! h'
      exact h ⟨N,by omega⟩ rfl
    · intro h j eq
      have := j.isLt
      change (j:ℕ)=N at eq
      omega
  simp only [count, halive]
  rw [tsum_eq_sum (s:=Finset.range N) (fun t ht => if_neg (Finset.mem_range.mpr.mt ht))]
  rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ≥0∞)) (fun t ht => if_pos (Finset.mem_range.mp ht))]
  simp [N]

theorem sweep_expected (E : CellLaws A c) (k : ℕ) :
    expected (sweep k) E = (n*m*k : ℕ) := by
  simp [expected,sweep_count,sweepLength_eq]

noncomputable def sample (k : ℕ) (i : Fin n) (j : Fin m) (u : Fin k) (ω : Tape n m) :=
  ω (some ((slot k (i,j) u : ℕ),(i,j)))

theorem sweep_board_eq (k : ℕ) (ω : Tape n m) :
    boardFromPast k (atStage (sweep k) ω (sweepLength n m k)) =
      empiricalBoard (sample k) ω := by
  ext i j
  apply congrArg (fun z : ℝ => z / k)
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [atStage, sample, history_recorded _ _ (slot k (i,j) u).isLt, sweep, sweepCell_slot]

omit [NeZero n] [NeZero m] in
private theorem sample_indep (E : CellLaws A c) (k : ℕ) (i : Fin n) (j : Fin m) :
    iIndepFun (fun u ω => sample k i j u ω - A i j) (law E) := by
  let pos : Fin k → Index n m := fun u => some ((slot k (i,j) u : ℕ),(i,j))
  have inj : pos.Injective := by
    intro x y eq
    have h : (slot k (i,j) x : ℕ) = (slot k (i,j) y : ℕ) :=
      congrArg Prod.fst (Option.some.inj eq)
    exact congrArg Prod.snd ((Fintype.equivFin _).injective (Fin.ext h))
  exact ((independent_coordinates E).precomp inj).comp (fun _ z => z - A i j)
    (fun _ => measurable_id.sub_const _)

omit [NeZero n] [NeZero m] in
private theorem sample_proxy (E : CellLaws A c) (k : ℕ) (i : Fin n) (j : Fin m) (u : Fin k) :
    HasSubgaussianMGF (fun ω => sample k i j u ω - A i j) c (law E) := by
  let ix : Index n m := some ((slot k (i,j) u : ℕ),(i,j))
  have h : HasSubgaussianMGF (fun z => z - A i j) c ((law E).map (fun ω => ω ix)) := by
    rw [marginal_map]
    exact E.proxy (i,j)
  exact HasSubgaussianMGF.of_map (μ:=law E) (Y:=fun ω : Tape n m => ω ix)
    (X:=fun z : ℝ => z - A i j) (measurable_pi_apply ix).aemeasurable h

/-- One and the same adaptive-model rule meets the error requirement for every
real matrix and every admissible family of observation laws. -/
theorem sweep_global {k : ℕ} (hk : 0<k) {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) (hc : 0<c)
    (budget : 8 * (c:ℝ) * Real.log (2 * n * m / δ) ≤ (k:ℝ) * ε^2) :
    globallyCorrect (n:=n) (m:=m) (sweep k) c ε δ := by
  intro B E
  refine ⟨Filter.Eventually.of_forall fun ω =>
    ⟨sweepLength n m k,(sweep_stops ..).mpr rfl⟩,?_⟩
  have bound := empirical_solver_confidence hk B (sample k) hε hδ hc (by simpa using budget)
    (sample_indep E k) (sample_proxy E k)
  have subset : error (sweep k) B ε ⊆
      {ω | ¬Good B ε (Selector.p (empiricalBoard (sample k) ω))
                     (Selector.q (empiricalBoard (sample k) ω))} := by
    rintro ω ⟨t,⟨ht,_⟩,bad⟩
    rw [(sweep_stops ..).mp ht] at bad
    change ¬ Good B ε (Selector.p (boardFromPast k (atStage (sweep k) ω (sweepLength n m k))))
      (Selector.q (boardFromPast k (atStage (sweep k) ω (sweepLength n m k)))) at bad
    rw [sweep_board_eq] at bad
    exact bad
  refine (measure_mono subset).trans ?_
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal bound

theorem pointwise_le_sweep (A : Fin n → Fin m → ℝ) {k : ℕ} (hk : 0<k)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) (hc : 0<c)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/δ) ≤ (k:ℝ)*ε^2) :
    pointwise A c ε δ ≤ (n*m*k : ℕ) := by
  exact pointwise_le (sweep_global hk hε hδ hc budget) (fun E => (sweep_expected E k).le)

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
