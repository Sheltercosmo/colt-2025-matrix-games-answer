import MatrixGames.EquilibriumCertificates.TournamentSchedule

/-! # A fixed-budget tournament on the adaptive raw observation tape -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout
open MeasureTheory ProbabilityTheory Real Set Function Augmentation
open scoped ENNReal NNReal BigOperators
noncomputable section

/-- The leaves can repeat options, and the portfolio is chosen at the
observable initial epoch. A sign reversal measures a minimum payoff. -/
structure Setup (n m a k : ℕ) where
  origin : ℕ
  depth : ℕ
  samples : ℕ → ℝ
  portfolio : Past → Fin a → ℝ
  portfolio_m : Measurable portfolio
  portfolio_valid : ∀ h,IsStrategy (portfolio h)
  arm : Fin k → Fin a → Cell n m
  leaf : ℕ → Fin k
  sign : ℝ
  sign_bound : |sign|≤1

variable {n m a k : ℕ} [NeZero a] [NeZero k]
variable (T : Setup n m a k)

abbrev width (g : ℕ) := capacity (T.samples g) a
abbrev clock (z : Match T.depth) := startOf T.origin T.depth (width T) z
abbrev rid (g : ℕ) := roundStart T.origin T.depth (width T) g
abbrev stop := rid T (T.depth+1)
def prior (h : Past) := T.portfolio (pastPrefix T.origin h)
omit [NeZero a] [NeZero k] in
private theorem measurable_prior : Measurable (prior T) := T.portfolio_m.comp (measurable_pastPrefix _)
omit [NeZero a] [NeZero k] in
private theorem valid_prior (h : Past) : IsStrategy (prior T h) := T.portfolio_valid _
private def dummy (g : ℕ) := mixedActionBatch (T.samples g) (prior T) (measurable_prior T)
    (fun _ => T.arm 0) measurable_const

def scoreAt (z : Match T.depth) (h : Past) :=
  T.sign*(dummy T z.1).readout (clock T z) (pastPrefix (clock T z+width T z.1) h)

private def atIndex (g : Fin (T.depth+1)) (j : ℕ) : Match T.depth :=
  ⟨g,⟨j%contestants T.depth g,Nat.mod_lt _ (by unfold contestants; positivity)⟩⟩

def allScores (h : Past) (g j : ℕ) :=
  if hg : g<T.depth+1 then scoreAt T (atIndex T ⟨g,hg⟩ j) h else 0

omit [NeZero a] [NeZero k] in
private theorem atIndex_id (z : Match T.depth) : atIndex T z.1 z.2.val=z := by
  rcases z with ⟨g,j⟩
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.mod_eq_of_lt j.isLt)))

theorem score_index (z : Match T.depth) (h : Past) :
    allScores T h z.1 z.2.val=scoreAt T z h := by rw [allScores,dif_pos z.1.isLt,atIndex_id]

theorem score_meas (g j : ℕ) : Measurable (fun h => allScores T h g j) := by
  by_cases hg : g<T.depth+1
  · simp only [allScores,dif_pos hg,scoreAt]
    exact measurable_const.mul (((dummy T _).measurable_readout _).comp (measurable_pastPrefix _))
  · simp [allScores,hg]

def survivor (z : Match T.depth) (h : Past) := winner T.leaf (allScores T h) z.1 z.2.val

private theorem survivor_m (z : Match T.depth) : Measurable (survivor T z) :=
  measurable_winner T.leaf (allScores T) (score_meas T) _ _

def matchBatch (z : Match T.depth) := mixedActionBatch (T.samples z.1) (prior T) (measurable_prior T)
    (fun h => T.arm (survivor T z h)) ((measurable_of_countable T.arm).comp (survivor_m T z))

def matchRule (base : Rule n m) := scheduleBatches base (clock T) (fun z => width T z.1) (matchBatch T)

theorem run_match (base : Rule n m) (z : Match T.depth) (i : Fin (width T z.1)) (h : Past) :
    (matchRule T base).cell (clock T z+i.val) h=(matchBatch T z).cell (pastPrefix (clock T z) h) i := by
  apply scheduleBatches_runs
  exact match_time_injective _ _ _ (fun g => Nat.add_pos_right _ (NeZero.pos a))

omit [NeZero a] [NeZero k] in
theorem ends (z : Match T.depth) : clock T z+width T z.1≤stop T :=
  (batch_ends_before_round _ _ _ z).trans ((roundStart_mono _ _ _) z.1.isLt)

private theorem score_same_stage (Q : Rule n m) (ω : Tape n m) {f : ℕ} (g : Fin (T.depth+1))
    (j : ℕ) (hf : rid T (g.val+1)≤f) : allScores T (atStage Q ω f) g j =
      allScores T (atStage Q ω (stop T)) g j := by
  let z := atIndex T g j
  have ef : clock T z+width T z.1≤f := (batch_ends_before_round _ _ _ z).trans hf
  simp only [allScores,dif_pos g.isLt,scoreAt]
  change T.sign*(dummy T z.1).readout (clock T z) (pastPrefix (clock T z+width T z.1) (atStage Q ω f)) =
    T.sign*(dummy T z.1).readout (clock T z) (pastPrefix (clock T z+width T z.1) (atStage Q ω (stop T)))
  rw [stage_prefix Q ω ef,stage_prefix Q ω (ends T z)]

theorem survivor_at_match (Q : Rule n m) (ω : Tape n m) (z : Match T.depth) :
    survivor T z (atStage Q ω (clock T z))=survivor T z (atStage Q ω (stop T)) := by
  apply winner_before; intro g lt j
  have hg : g<T.depth+1 := lt.trans z.1.isLt
  apply score_same_stage T Q ω ⟨g,hg⟩ j
  exact ((roundStart_mono _ _ _) (show g+1≤z.1.val from lt)).trans (Nat.le_add_right _ _)

def payoff (A : Fin n → Fin m → ℝ) (u : Past) (i : Fin k) :=
  T.sign*(∑ j,T.portfolio u j*A (T.arm i j).1 (T.arm i j).2)

theorem match_error {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (hc : 0<c) (E : CellLaws A c)
    (Q : Rule n m) (z : Match T.depth)
    (runs : ∀ i : Fin (width T z.1),∀ h, Q.cell (clock T z+i.val) h=(matchBatch T z).cell (pastPrefix (clock T z) h) i)
    (hs : 0<T.samples z.1) {d : ℝ} (dp : 0<d) (S : Set Past) (mS : MeasurableSet S) :
    (law E).real {ω | let root:=atStage Q ω T.origin; let endp:=atStage Q ω (stop T); root∈S ∧
      d < |scoreAt T z endp - payoff T A root (survivor T z endp)|} ≤
      (law E).real ((fun ω => atStage Q ω T.origin) ⁻¹' S)*(2*exp (-d^2*T.samples z.1/(2*c))) := by
  let R := (pastPrefix T.origin) ⁻¹' S
  have orig := origin_le_start T.origin T.depth (width T) z
  have h := mixed_action_tail hc E Q hs dp (clock T z) (prior T) (measurable_prior T) (valid_prior T)
    (fun y => T.arm (survivor T z y)) ((measurable_of_countable T.arm).comp (survivor_m T z)) runs R ((measurable_pastPrefix _) mS)
  have rflw (h' : Past) : (matchBatch T z).readout (clock T z) h'=(dummy T z.1).readout (clock T z) h' := rfl
  change law E {ω | let h' := atStage Q ω (clock T z); h'∈R ∧ d < |(matchBatch T z).readout (clock T z) (atStage Q ω (clock T z+width T z.1)) -
    ∑ j, prior T h' j*A (T.arm (survivor T z h') j).1 (T.arm (survivor T z h') j).2|} ≤ _ at h
  have sub : {ω | let root:=atStage Q ω T.origin; let endp:=atStage Q ω (stop T); root∈S ∧
      d < |scoreAt T z endp - payoff T A root (survivor T z endp)|} ⊆ {ω | let h' := atStage Q ω (clock T z); h'∈R ∧ d < |(matchBatch T z).readout (clock T z) (atStage Q ω (clock T z+width T z.1)) - ∑ j, prior T h' j*A (T.arm (survivor T z h') j).1 (T.arm (survivor T z h') j).2|} := by
    intro ω ev
    change _ ∧ _ at ev
    refine ⟨?_,?_⟩
    · change pastPrefix T.origin (atStage Q ω (clock T z))∈S
      rw [stage_prefix _ _ orig]; exact ev.1
    · have hh := ev.2
      simp only [scoreAt,payoff,stage_prefix Q ω (ends T z),←mul_sub,abs_mul] at hh
      simp only [rflw,prior,stage_prefix Q ω orig,survivor_at_match T Q ω]
      exact hh.trans_le ((mul_le_mul_of_nonneg_right T.sign_bound (abs_nonneg _)).trans_eq (one_mul _))
  have dummySet := (measure_mono (μ:=law E) sub).trans h
  have same : (fun ω => atStage Q ω (clock T z)) ⁻¹' R=(fun ω => atStage Q ω T.origin) ⁻¹' S := by
    ext ω; change pastPrefix T.origin (atStage Q ω (clock T z))∈S ↔ _
    rw [stage_prefix _ _ orig]; rfl
  rw [same] at dummySet
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤2*exp (-d^2*T.samples z.1/(2*c)))] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) dummySet

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Knockout
