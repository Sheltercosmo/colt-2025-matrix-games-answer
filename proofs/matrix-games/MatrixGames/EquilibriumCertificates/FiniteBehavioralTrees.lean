import MatrixGames.EquilibriumCertificates.BehavioralChoice

/-! Behavioralization on every deterministic table of potential bin observations. -/
namespace GameUniqueness.EquilibriumCertificates.Behavioral
open MeasureTheory Set Finset ReportLottery
open scoped BigOperators
noncomputable section

inductive Tree (D Q Y : Type*) : ℕ → Type _
  | leaf : D → Tree D Q Y 0
  | step {k : ℕ} : D → (Q → Y → Tree D Q Y k) → Tree D Q Y (k+1)

variable {Ω Q Y : Type*} [MeasurableSpace Ω] [Fintype Q] {n m N : ℕ}
abbrev Hidden (Ω Q Y : Type*) [MeasurableSpace Ω] (n m : ℕ) := Tree (PrivateNode Ω Q n m) Q Y
abbrev Public (Q Y : Type*) [Fintype Q] (n m N : ℕ) := Tree (PublicNode Q n m N) Q Y
abbrev Bins (Q Y : Type*) := ℕ → Q → Option Y

/-- Metadata probes describe arbitrary events in the joint stopping time and
direct-return flag. Failure probes test one real alternative board. -/
inductive Probe (n m : ℕ)
  | failure : (Fin n → Fin m → ℝ) → Probe n m
  | metadata : (ℕ → Bool → Bool) → Probe n m

def test (p : Probe n m) (ε : ℝ) (t : ℕ) (v : Option (Report n m)) : Prop := match p,v with
  | .failure A,some x => x ∈ errors A ε
  | .failure _,none => False
  | .metadata h,v => h t v.isSome = true

open Classical in
def deferScore (p : Probe n m) (ε : ℝ) (t : ℕ) : ℝ := if test p ε t none then 1 else 0

def directScore (p : Probe n m) (ε : ℝ) (t : ℕ) (D : PublicNode Q n m N) : ℝ := match p with
  | .failure A => empirical A ε D.report
  | .metadata h => if h t true then 1 else 0

def budget (p : Probe n m) (γ : ℝ) : ℝ := match p with
  | .failure _ => γ
  | .metadata _ => 0

theorem nonneg_budget (p : Probe n m) {γ : ℝ} (hg : 0≤γ) : 0≤budget p γ := by cases p <;> simp [budget,hg]

/-- The private decision at a node with tag fixed to k. -/
def finish (c : PrivateNode Ω Q n m) (z : Ω) (t : ℕ)
    (next : Q → ℕ × Option (Report n m)) : Kind Q → ℕ × Option (Report n m)
  | .inl true => (t,some (c.offer z))
  | .inl false => (t,none)
  | .inr q => next q

def result (b : Bins Q Y) (z : Ω) : {k : ℕ} → Hidden Ω Q Y n m k → ℕ → ℕ × Option (Report n m)
  | _,.leaf c,t => finish c z t (fun _ => (t,none)) (c.kind z)
  | _,.step c kids,t => finish c z t (fun q => match b t q with
      | none => (t+1,none)
      | some y => result b z (kids q y) (t+1)) (c.kind z)

def makeTree {ε γ : ℝ} (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ) :
    {k : ℕ} → Hidden Ω Q Y n m k → ProbabilityMeasure Ω → Public Q Y n m N k
  | _,.leaf c,μ => .leaf (publicChoice c μ he hg hN)
  | _,.step c kids,μ => .step (publicChoice c μ he hg hN)
      (fun q y => makeTree he hg hN (kids q y) (nextSeed c μ (.inr q)))

def mix (c : PublicNode Q n m N) (p : Probe n m) (ε : ℝ) (t : ℕ) (next : Q→ℝ) :=
  ∑ k, c.lottery.mass k * (match k with
    | .inl true => directScore p ε t c
    | .inl false => deferScore p ε t
    | .inr q => next q)

def probability (b : Bins Q Y) (p : Probe n m) (ε : ℝ) :
    {k : ℕ} → Public Q Y n m N k → ℕ → ℝ
  | _,.leaf c,t => mix c p ε t (fun _ => deferScore p ε t)
  | _,.step c kids,t => mix c p ε t (fun q => match b t q with
      | none => deferScore p ε (t+1)
      | some y => probability b p ε (kids q y) (t+1))

omit [Fintype Q] in
private theorem terminal_m (p : Probe n m) (c : PrivateNode Ω Q n m) (t : ℕ) (ε : ℝ) :
    MeasurableSet {z | test p ε t (some (c.offer z))} := by
  cases p with
  | failure A => exact c.offer_m (measurable_errors A ε)
  | metadata h => exact MeasurableSet.const (h t true = true)

private theorem case_measurable (c : PrivateNode Ω Q n m) (U : Kind Q → Set Ω)
    (hm : ∀ i, MeasurableSet (U i)) : MeasurableSet {z | z∈U (c.kind z)} := by
  have eq : {z | z∈U (c.kind z)} = ⋃ k, fiber c k∩U k := by
    ext z; simp only [fiber,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff,
      Set.mem_preimage,Set.mem_singleton_iff,exists_eq_left']
  rw [eq]
  exact MeasurableSet.iUnion fun k => (c.measurable_fiber k).inter (hm k)

private def successful (p : Probe n m) (ε : ℝ) (v : ℕ × Option (Report n m)) := test p ε v.1 v.2

theorem result_measurable (p : Probe n m) (ε : ℝ) (b : Bins Q Y) :
    ∀ {k} (T : Hidden Ω Q Y n m k) (t : ℕ), MeasurableSet {z | successful p ε (result b z T t)} := by
  intro k T; induction T with
  | leaf c =>
    intro t
    simp only [result]
    apply case_measurable c (fun i => {z | successful p ε (finish c z t (fun _ => (t,none)) i)})
    rintro (f|q)
    · cases f; exacts [MeasurableSet.const (test p ε t none),terminal_m p c t ε]
    · exact MeasurableSet.const (test p ε t none)
  | step c kids ih =>
    intro t
    simp only [result]
    apply case_measurable c (fun i => {z | successful p ε (finish c z t (fun q =>
      match b t q with | none => (t+1,none) | some y => result b z (kids q y) (t+1)) i)})
    rintro (f|q)
    · cases f; exacts [MeasurableSet.const (test p ε t none),terminal_m p c t ε]
    · change MeasurableSet {z | successful p ε (match b t q with | none => (t+1,none) | some y => result b z (kids q y) (t+1))}
      cases h : b t q <;> simp only [h]
      · exact MeasurableSet.const (test p ε (t+1) none)
      · exact ih _ _ _

private theorem fixed_defer (ν : ProbabilityMeasure Ω) (p : Probe n m) (ε : ℝ) (t : ℕ) :
    (ν:Measure Ω).real {_z : Ω | successful p ε (t,none)} = deferScore p ε t := by
  classical
  by_cases h : test p ε t none <;> simp [successful,deferScore,h]

private theorem direct_distance (μ : ProbabilityMeasure Ω) (c : PrivateNode Ω Q n m)
    (p : Probe n m) {ε γ : ℝ} (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ) (t : ℕ) :
    |directScore p ε t (publicChoice c μ he hg hN) -
      (nextSeed c μ (.inl true):Measure Ω).real {z | successful p ε (t,some (c.offer z))}| ≤ budget p γ := by
  cases p with
  | failure A => exact report_error c μ he hg hN A
  | metadata h => cases e : h t true <;> simp [successful,budget,directScore,test,e]

private theorem sum_distance {I : Type*} [Fintype I] (w : FiniteExperiment.Lottery I)
    (x y : I→ℝ) (e : ℝ) (h : ∀ i, |x i-y i|≤e) : |(∑ i, w.mass i*x i)-(∑ i,w.mass i*y i)|≤e := by
  rw [←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, w.mass i*e := sum_le_sum fun i _ => by
      rw [←mul_sub,abs_mul,abs_of_nonneg (w.nonneg i)]
      exact mul_le_mul_of_nonneg_left (h i) (w.nonneg i)
    _ = e := by rw [←sum_mul,w.total,one_mul]

private theorem node_distance (μ : ProbabilityMeasure Ω) (c : PrivateNode Ω Q n m) (p : Probe n m)
    {ε γ : ℝ} (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ) (t : ℕ)
    (x : Q→ℝ) (U : Q→Ω→ℕ×Option (Report n m))
    (hm : ∀ q, MeasurableSet {z | successful p ε (U q z)})
    (dist : ∀ q, |x q - (nextSeed c μ (.inr q):Measure Ω).real {z | successful p ε (U q z)}| ≤ budget p γ) :
    |mix (publicChoice c μ he hg hN) p ε t x -
      (μ:Measure Ω).real {z | successful p ε (finish c z t (fun q => U q z) (c.kind z))}| ≤ budget p γ := by
  let D (k : Kind Q) := {z | successful p ε (finish c z t (fun q => U q z) k)}
  have dm (k) : MeasurableSet (D k) := by
    rcases k with (f|q)
    · cases f; exacts [MeasurableSet.const (test p ε t none),terminal_m p c t ε]
    · exact hm q
  rw [show {z | successful p ε (finish c z t (fun q => U q z) (c.kind z))}={z | z∈D (c.kind z)} from rfl,
    disintegrate c μ D dm]
  apply sum_distance (choiceLottery c μ)
  intro k
  rcases k with (f|q)
  · cases f
    · change |deferScore p ε t - _| ≤ _
      rw [show (nextSeed c μ (.inl false):Measure Ω).real (D (.inl false))=_ from fixed_defer _ p ε t,sub_self,abs_zero]
      exact nonneg_budget p hg.le
    · exact direct_distance μ c p he hg hN t
  · exact dist q

/-- One public tree works for every table of potential observations and every
real board. Its joint stopping/deferral distribution is exact, while the
direct-error probability changes by at most one terminal approximation. -/
theorem tree_comparison {ε γ : ℝ} (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ)
    (p : Probe n m) (b : Bins Q Y) : ∀ {k} (T : Hidden Ω Q Y n m k)
    (μ : ProbabilityMeasure Ω) (t : ℕ),
    |probability b p ε (makeTree he hg hN T μ) t - (μ:Measure Ω).real
       {z | test p ε (result b z T t).1 (result b z T t).2}| ≤ budget p γ := by
  intro k T; induction T with
  | leaf c =>
    intro μ t
    simp only [probability,makeTree,result]
    apply node_distance μ c p he hg hN t (fun _ => deferScore p ε t) (fun _ _ => (t,none))
    · exact fun _ => MeasurableSet.const (test p ε t none)
    · intro q; rw [fixed_defer,sub_self,abs_zero]; exact nonneg_budget p hg.le
  | step c kids ih =>
    intro μ t
    simp only [probability,makeTree,result]
    apply node_distance μ c p he hg hN t _ (fun q z => match b t q with
      | none => (t+1,none) | some y => result b z (kids q y) (t+1))
    · intro q; cases h : b t q <;> simp only [h]
      · exact MeasurableSet.const (test p ε (t+1) none)
      · exact result_measurable p ε b _ _
    · intro q; cases h : b t q <;> simp only [h]
      · rw [fixed_defer,sub_self,abs_zero]; exact nonneg_budget p hg.le
      · exact ih _ _ _ _

end
end GameUniqueness.EquilibriumCertificates.Behavioral
