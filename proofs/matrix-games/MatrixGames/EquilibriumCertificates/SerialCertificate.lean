import MatrixGames.EquilibriumCertificates.RandomStartContrast
import MatrixGames.EquilibriumCertificates.CappedSampling

/-! Serialization of a list of contrast tests. The cursor holds the index of
the current test and the time of its first sample. At each block boundary the
rule recomputes that test's running average from its observable history. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

namespace GameUniqueness.EquilibriumCertificates.SerialCertificate
open AdaptiveExperiment RandomStartContrast BlockContrast SequentialContrast

variable {n m : ℕ}

noncomputable def observedAverage (T : Test n m) (o j : ℕ) (h : ℕ → ℝ) : ℝ :=
  (∑ b : Fin (j+1), ∑ v : Fin T.length,
    T.design.weight v * h (o+(v.val+b.val*T.length)))/(j+1 : ℕ)

def passes (T : Test n m) (o t : ℕ) (h : ℕ → ℝ) : Prop :=
  ∃ j : ℕ, t+1=o+(j+1)*T.length ∧ |observedAverage T o j h-T.center| ≤ T.tolerance/3

private theorem passes_m (T : Test n m) (o t : ℕ) : MeasurableSet {h | passes T o t h} := by
  unfold passes
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases he : t+1=o+(j+1)*T.length
  · simp only [he, true_and]
    unfold observedAverage
    exact measurableSet_le (by fun_prop) measurable_const
  · simp [he]

theorem block_before {L o j : ℕ} (b : Fin (j+1)) (v : Fin L) :
    o+(v.val+b.val*L) < o+(j+1)*L := by
  have hb := Nat.mul_le_mul_right L (Nat.succ_le_of_lt b.isLt)
  rw [Nat.succ_mul] at hb
  have := v.isLt
  omega

theorem passes_congr (T : Test n m) (o t : ℕ) {h g : ℕ → ℝ}
    (eq : ∀ s, s<t+1 → h s=g s) : passes T o t h ↔ passes T o t g := by
  have avg (j : ℕ) (he : t+1=o+(j+1)*T.length) :
      observedAverage T o j h = observedAverage T o j g := by
    unfold observedAverage
    congr 1
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ =>
      congrArg (_ * ·) (eq _ (he ▸ block_before b v))
  constructor <;> rintro ⟨j,he,hp⟩
  · exact ⟨j,he,avg j he ▸ hp⟩
  · exact ⟨j,he,(avg j he).symm ▸ hp⟩

abbrev Cursor := ℕ × ℕ

noncomputable def advance (T : ℕ → Test n m) (t : ℕ) (h : ℕ → ℝ) (s : Cursor) : Cursor := by
  classical
  exact if passes (T s.1) s.2 t h then (s.1+1,t+1) else s

noncomputable def state (T : ℕ → Test n m) (h : ℕ → ℝ) : ℕ → Cursor
  | 0 => (0,0)
  | t+1 => advance T t h (state T h t)

theorem state_m (T : ℕ → Test n m) (t : ℕ) : Measurable (fun h => state T h t) := by
  classical
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hm : Measurable (fun z : (ℕ → ℝ) × Cursor => advance T t z.1 z.2) := by
      apply measurable_from_prod_countable
      intro s
      change Measurable (fun h => if passes (T s.1) s.2 t h then (s.1+1,t+1) else s)
      exact measurable_const.ite (passes_m (T s.1) s.2 t) measurable_const
    exact hm.comp (measurable_id.prodMk ih)

theorem state_congr (T : ℕ → Test n m) {h g : ℕ → ℝ} (t : ℕ)
    (eq : ∀ s, s<t → h s=g s) : state T h t=state T g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state,state,ih (fun s hs => eq s (Nat.lt_succ_of_lt hs))]
    unfold advance
    rw [propext (passes_congr _ _ _ eq)]

theorem state_step (T : ℕ → Test n m) (h : ℕ → ℝ) (t : ℕ) :
    state T h (t+1)=state T h t ∨ state T h (t+1)=((state T h t).1+1,t+1) := by
  change advance T t h (state T h t)=_ ∨ advance T t h (state T h t)=_
  unfold advance
  split <;> simp

theorem index_mono (T : ℕ → Test n m) (h : ℕ → ℝ) :
    Monotone (fun t => (state T h t).1) := by
  apply monotone_nat_of_le_succ
  intro t
  rcases state_step T h t with he|he <;> simp [he]

theorem offset_le (T : ℕ → Test n m) (h : ℕ → ℝ) (t : ℕ) : (state T h t).2 ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases state_step T h t with he|he
    · rw [he]; omega
    · rw [he]

theorem state_at_offset (T : ℕ → Test n m) (h : ℕ → ℝ) (t : ℕ) :
    state T h (state T h t).2 = state T h t := by
  induction t with
  | zero => rfl
  | succ t ih => rcases state_step T h t with he|he <;> rw [he] <;> simp_all

theorem same_index {T : ℕ → Test n m} {h : ℕ → ℝ} {s t : ℕ} (st : s≤t)
    (he : (state T h s).1=(state T h t).1) : state T h s=state T h t := by
  induction t with
  | zero => have := Nat.eq_zero_of_le_zero st; subst s; rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le st with rfl|lt
    · rfl
    rcases state_step T h t with ht|ht
    · rw [ht] at he ⊢
      exact ih (by omega) he
    · rw [ht] at he
      have mono : (state T h s).1≤(state T h t).1 := index_mono T h (show s≤t by omega)
      change (state T h s).1=(state T h t).1+1 at he
      omega

theorem active_between {T : ℕ → Test n m} {h : ℕ → ℝ} {s t : ℕ}
    (lo : (state T h t).2≤s) (hi : s≤t) : state T h s = state T h t := by
  apply same_index hi
  apply le_antisymm (index_mono T h hi)
  have hh := index_mono T h lo
  simpa [state_at_offset] using hh

noncomputable def query (T : ℕ → Test n m) (t : ℕ) (s : Cursor) : Cell n m :=
  (T s.1).design.cell ⟨(t-s.2)%(T s.1).length,Nat.mod_lt _ (T s.1).positive⟩

noncomputable def serial (T : ℕ → Test n m) (N : ℕ) (x : Answer n m) : Rule n m where
  cell t h := query T t (state T h.2 t)
  halt t h := decide (N≤(state T h.2 t).1)
  advice _ _ := x
  cell_m t := (measurable_of_countable (query T t)).comp ((state_m T t).comp measurable_snd)
  halt_m t := (measurable_of_countable (fun s : Cursor => decide (N≤s.1))).comp
    ((state_m T t).comp measurable_snd)
  advice_m _ := measurable_const

noncomputable def observed (P : Rule n m) (ω : Tape n m) (t : ℕ) := observation P t ω

theorem observed_state (P : Rule n m) (T : ℕ → Test n m) (ω : Tape n m) (t : ℕ) :
    state T (atStage P ω t).2 t = state T (observed P ω) t :=
  state_congr T t fun _ lt => history_recorded P ω lt

noncomputable def entry (P : Rule n m) (T : ℕ → Test n m) (i : ℕ) : Entry P where
  gate o := {h | state T h.2 o=(i,o)}
  measurable o := ((state_m T o).comp measurable_snd) (measurableSet_singleton _)
  disjoint := by
    intro u v ne
    apply Set.disjoint_left.mpr
    intro ω hu hv
    change state T (atStage P ω u).2 u=(i,u) at hu
    change state T (atStage P ω v).2 v=(i,v) at hv
    rw [observed_state] at hu hv
    have he : (state T (observed P ω) u).1=(state T (observed P ω) v).1 := by rw [hu,hv]
    have eq := (le_total u v).elim (fun h => same_index h he) (fun h => (same_index h he.symm).symm)
    rw [hu,hv] at eq
    exact ne (congrArg Prod.snd eq)

theorem arrival_iff (P : Rule n m) (T : ℕ → Test n m) (i o : ℕ) (ω : Tape n m) :
    ω ∈ arrival (entry P T i) o ↔ state T (observed P ω) o=(i,o) := by
  change state T (atStage P ω o).2 o=(i,o) ↔ _
  rw [observed_state]

theorem serial_observation {T : ℕ → Test n m} {N : ℕ} {x : Answer n m} {ω : Tape n m}
    {i o t : ℕ} (hs : state T (observed (serial T N x) ω) t=(i,o))
    (b : ℕ) (v : Fin (T i).length) (hi : o+(v.val+b*(T i).length) ≤ t) :
    observed (serial T N x) ω (o+(v.val+b*(T i).length)) =
      ω (some (o+(v.val+b*(T i).length),(T i).design.cell v)) := by
  let s := o+(v.val+b*(T i).length)
  have lo : (state T (observed (serial T N x) ω) t).2 ≤ s := by rw [hs]; exact Nat.le_add_right _ _
  have he : state T (observed (serial T N x) ω) s=(i,o) := (active_between lo hi).trans hs
  change ω (some (s,query T s (state T (atStage (serial T N x) ω s).2 s))) = _
  rw [observed_state,he]
  simp [query,s, Nat.mod_eq_of_lt v.isLt]

theorem serial_average {T : ℕ → Test n m} {N : ℕ} {x : Answer n m} {ω : Tape n m}
    {i o t j : ℕ} (hs : state T (observed (serial T N x) ω) t=(i,o))
    (hi : o+(j+1)*(T i).length ≤ t+1) :
    observedAverage (T i) o j (observed (serial T N x) ω) =
      SequentialContrast.average (BlockContrast.read (atTime (T i).design o)) j ω := by
  unfold observedAverage SequentialContrast.average
  congr 1
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ =>
    congrArg (_ * ·) (serial_observation hs b v (by have h := block_before (o:=o) b v; omega))

private theorem pass_on_step {T : ℕ → Test n m} {N : ℕ} {x : Answer n m} {ω : Tape n m}
    {i t : ℕ} (h0 : (state T (observed (serial T N x) ω) t).1 = i)
    (h1 : i < (state T (observed (serial T N x) ω) (t+1)).1) :
    ω ∈ accepted (entry (serial T N x) T i) (T i).design (T i).center (T i).tolerance := by
  classical
  let h := observed (serial T N x) ω
  let o := (state T h t).2
  have hs : state T h t = (i,o) := Prod.ext h0 rfl
  have pa : passes (T i) o t h := by
    by_contra! no
    change i < (advance T t h (state T h t)).1 at h1
    simp [hs,advance,no] at h1
  obtain ⟨j,hj,hpass⟩ := pa
  apply mem_iUnion.mpr
  refine ⟨j,mem_iUnion.mpr ⟨o,?_,?_⟩⟩
  · exact (arrival_iff _ _ _ _ _).mpr ((state_at_offset T h t).trans hs)
  · change |SequentialContrast.average (BlockContrast.read (atTime (T i).design o)) j ω - _| ≤ _
    rwa [←serial_average hs hj.ge]

theorem passed_before {T : ℕ → Test n m} {N : ℕ} {x : Answer n m} {ω : Tape n m}
    {i t : ℕ} (hi : i<(state T (observed (serial T N x) ω) t).1) :
    ω ∈ accepted (entry (serial T N x) T i) (T i).design (T i).center (T i).tolerance := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ t ih =>
    by_cases prev : i<(state T (observed (serial T N x) ω) t).1
    · exact ih prev
    · rcases state_step T (observed (serial T N x) ω) t with he|he
      · exact False.elim (prev (he ▸ hi))
      · have hi' := hi
        rw [he] at hi'
        change i < (state T (observed (serial T N x) ω) t).1+1 at hi'
        exact pass_on_step (by omega) hi

theorem serial_error {T : ℕ → Test n m} {N : ℕ} {x : Answer n m}
    {B : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws B c) {ε : ℝ} (i : Fin N)
    (bad : (T i).tolerance ≤ |target (T i).design B-(T i).center|)
    (hv : 0<proxy (T i).design c) (hr : ratio (T i).tolerance (proxy (T i).design c)<1) :
    law E (error (serial T N x) B ε) ≤ testError (T i) c := by
  refine (measure_mono (t:=accepted (entry (serial T N x) T i) (T i).design (T i).center (T i).tolerance) ?_).trans ?_
  · rintro ω ⟨t,⟨stop,_⟩,_⟩
    change decide (N≤(state T (atStage (serial T N x) ω t).2 t).1)=true at stop
    rw [decide_eq_true_eq,observed_state] at stop
    exact passed_before (lt_of_lt_of_le i.isLt stop)
  · exact (RandomStartContrast.false_acceptance _ _ E (T i).tolerance_pos bad hv hr).trans
      ((mul_le_mul_right' (reached_le_one _ E) _).trans_eq (one_mul _))

theorem earlier_blocks_failed {T : ℕ → Test n m} {N : ℕ} {x : Answer n m} {ω : Tape n m}
    {i o t b : ℕ} (hs : state T (observed (serial T N x) ω) t=(i,o))
    (hb : o+b*(T i).length ≤ t) :
    ω ∈ reading (entry (serial T N x) T i) (T i).design (T i).center (T i).tolerance b := by
  let h := observed (serial T N x) ω
  apply mem_iUnion.mpr
  change state T h t=(i,o) at hs
  have ha : state T h o=(i,o) := by simpa only [hs] using state_at_offset T h t
  refine ⟨o,(arrival_iff _ _ _ _ _).mpr ha,?_⟩
  intro j hp
  let e := o+(j.val+1)*(T i).length
  have el : e≤t := Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)) _) hb
  have pos : o < e := Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.zero_lt_succ _) (T i).positive)
  obtain ⟨s,es⟩ : ∃ s, e=s+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have lo : (state T h t).2≤s := by rw [hs]; simp only; omega
  have ls : s≤t := by omega
  have ss : state T h s=(i,o) := (active_between lo ls).trans hs
  have he : state T h (s+1) = (i,o) := (active_between (lo.trans (Nat.le_succ _)) (by omega)).trans hs
  have pass' : passes (T i) o s h := by
    refine ⟨j.val,es.symm,?_⟩
    change |observedAverage (T i) o j h - _| ≤ _
    rw [serial_average ss (le_of_eq es)]
    exact hp
  change advance T s h (state T h s)=(i,o) at he
  simp [advance,ss,pass'] at he

private noncomputable def charge (T : ℕ → Test n m) (h : ℕ → ℝ) (i t : ℕ) : ℝ≥0∞ :=
  if (state T h t).1=i then 1 else 0

private theorem sum_charge (T : ℕ → Test n m) (h : ℕ → ℝ) (N t : ℕ) :
    (∑ i : Fin N, charge T h i t) = if (state T h t).1 < N then 1 else 0 := by
  classical
  by_cases lt : (state T h t).1<N
  · rw [if_pos lt,Finset.sum_eq_single (⟨_,lt⟩:Fin N)]
    · simp [charge]
    · intro i _ ne
      exact if_neg (fun eq => ne (Fin.ext eq.symm))
    · simp
  · rw [if_neg lt]
    apply Finset.sum_eq_zero
    intro i _
    unfold charge
    have ne : (state T h t).1 ≠ i.val := by intro eq; exact lt (eq.symm ▸ i.isLt)
    simp [ne]

theorem count_by_test (T : ℕ → Test n m) (N : ℕ) (x : Answer n m) (ω : Tape n m) :
    count (serial T N x) ω =
      ∑ i : Fin N, ∑' t, charge T (observed (serial T N x) ω) i t := by
  classical
  let P := serial T N x
  let h := observed P ω
  have stop (t : ℕ) : stops P t ω ↔ N≤(state T h t).1 := by
    change decide (N≤(state T (atStage P ω t).2 t).1)=true ↔ _
    rw [decide_eq_true_eq,observed_state]
  have alive (t : ℕ) : (∀ j : Fin (t+1), ¬stops P j ω) ↔ (state T h t).1<N := by
    constructor
    · intro all
      exact lt_of_not_ge (fun ge => all ⟨t,Nat.lt_succ_self _⟩ ((stop t).mpr ge))
    · intro hi j hj
      exact (not_le_of_gt hi) (((stop _).mp hj).trans (index_mono T h (Nat.le_of_lt_succ j.isLt)))
  change (∑' t, if ∀ j : Fin (t+1), ¬stops P j ω then 1 else 0) = _
  simp_rw [alive, ←sum_charge T h N]
  simpa only [tsum_fintype] using
    (ENNReal.tsum_comm (f:=fun (t : ℕ) (i : Fin N) => charge T h i t))

private theorem remove_prefix (f : ℕ → ℝ≥0∞) (o : ℕ) (h : ∀ u, u<o → f u=0) :
    (∑' t, f t) = ∑' u, f (u+o) := by
  have he := Summable.sum_add_tsum_nat_add' (f:=f) (k:=o) ENNReal.summable
  rw [Finset.sum_eq_zero (fun u hu => h u (Finset.mem_range.mp hu)),zero_add] at he
  exact he.symm

private theorem test_charge_bound (T : ℕ → Test n m) (N : ℕ) (x : Answer n m) (ω : Tape n m)
    (i : ℕ) : (∑' t, charge T (observed (serial T N x) ω) i t) ≤
      ((T i).length:ℝ≥0∞) * blockCount (entry (serial T N x) T i)
        (T i).design (T i).center (T i).tolerance ω := by
  classical
  let h := observed (serial T N x) ω
  by_cases active : ∃ s, (state T h s).1=i
  · obtain ⟨s,hs⟩ := active
    let o := (state T h s).2
    have fixed (t : ℕ) (hi : (state T h t).1=i) : state T h t=(i,o) := by
      have eq := (le_total t s).elim (fun lt => same_index lt (hi.trans hs.symm))
        (fun lt => (same_index lt (hs.trans hi.symm)).symm)
      exact eq.trans (Prod.ext hs rfl)
    have start (t : ℕ) (ht : t<o) : charge T h i t=0 := by
      apply if_neg
      intro hi
      have he := fixed t hi
      have le := offset_le T h t
      rw [he] at le
      exact (Nat.not_le_of_lt ht) le
    let f := fun t => charge T h i t
    have shift : (∑' t, f t) = ∑' u, f (u+o) := remove_prefix f o start
    change (∑' t, f t) ≤ _
    rw [shift]
    letI : NeZero (T i).length := ⟨(T i).positive.ne'⟩
    let e := (Nat.divModEquiv (T i).length).symm
    rw [← e.tsum_eq (fun u => f (u+o)),ENNReal.tsum_prod']
    unfold blockCount
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro b
    let S := reading (entry (serial T N x) T i) (T i).design (T i).center (T i).tolerance b
    calc
      _ ≤ ∑' _ : Fin (T i).length, S.indicator (fun _ => (1:ℝ≥0∞)) ω := by
        apply ENNReal.tsum_le_tsum
        intro v
        let t := e (b,v)+o
        by_cases he : (state T h t).1=i
        · have hb : o+b*(T i).length ≤ t := by
            change o+b*(T i).length ≤ b*(T i).length+v.val+o
            omega
          have mem : ω∈S := earlier_blocks_failed (fixed t he) hb
          change charge T h i t ≤ _
          simp [charge,he,Set.indicator_of_mem mem]
        · change charge T h i t ≤ _
          simp [charge,he]
      _ = _ := by simp [tsum_fintype,nsmul_eq_mul,S]
  · have all (t : ℕ) : charge T h i t=0 := if_neg (fun he => active ⟨t,he⟩)
    change (∑' t, charge T h i t) ≤ _
    simp [all]

theorem count_le_familyWork (T : ℕ → Test n m) (N : ℕ) (x : Answer n m) (ω : Tape n m) :
    count (serial T N x) ω ≤ familyWork (fun i : Fin N => entry (serial T N x) T i)
      (fun i : Fin N => T i) ω := by
  rw [count_by_test]
  exact Finset.sum_le_sum fun i _ => test_charge_bound T N x ω i

theorem serial_expected (T : ℕ → Test n m) (N : ℕ) (x : Answer n m)
    {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c)
    (names : ∀ i : Fin N, (T i).center = target (T i).design A)
    (hv : ∀ i : Fin N, 0<proxy (T i).design c)
    (hr : ∀ i : Fin N, ratio (T i).tolerance (proxy (T i).design c)<1) :
    expected (serial T N x) E ≤ ∑ i : Fin N, (T i).length * (1+testError (T i) c) := by
  refine (lintegral_mono (count_le_familyWork T N x)).trans
    ((expected_family_work _ _ E names hv hr).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_left'
  exact (mul_le_mul_right' (reached_le_one _ E) _).trans_eq (one_mul _)

/-- A named family gives an operational upper bound after adding a fresh
globally valid fallback. One separating test suffices on each wrong matrix. -/
theorem pointwise_le_tests [NeZero n] [NeZero m] (T : ℕ → Test n m) (N : ℕ) (x : Answer n m)
    {A : Fin n → Fin m → ℝ} {c : ℝ≥0} {ε α β : ℝ} (hε : 0<ε) (hα : 0≤α)
    (hβ : 0<β) (hc : 0<c) {k : ℕ} (hk : 0<k)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2)
    (names : ∀ i : Fin N, (T i).center = target (T i).design A)
    (hv : ∀ i : Fin N, 0<proxy (T i).design c)
    (hr : ∀ i : Fin N, ratio (T i).tolerance (proxy (T i).design c)<1)
    (errors : ∀ i : Fin N, testError (T i) c ≤ ENNReal.ofReal α)
    (separates : ∀ B, ¬Good B ε x.1 x.2 → ∃ i : Fin N,
      (T i).tolerance ≤ |target (T i).design B-(T i).center|) :
    pointwise A c ε (α+β) ≤ 2*min
      (∑ i : Fin N, (T i).length * (1+testError (T i) c)) (sweepLength n m k : ℝ≥0∞) := by
  apply pointwise_le_cappedSweep (serial T N x) hk hε hα hβ hc _ budget
  · intro E
    exact serial_expected T N x E names hv hr
  · intro B E
    by_cases good : Good B ε x.1 x.2
    · have he : error (serial T N x) B ε = ∅ := by
        apply Set.Subset.antisymm _ (Set.empty_subset _)
        rintro ω ⟨t,_,bad⟩
        exact False.elim (bad good)
      simp [he]
    · obtain ⟨i,sep⟩ := separates B good
      exact (serial_error E i sep (hv i) (hr i)).trans (errors i)

/-- Reindex the same result by any finite family of contrasts. -/
theorem pointwise_le_finite_tests [NeZero n] [NeZero m] {ι : Type*} [Fintype ι]
    (T : ι → Test n m) (x : Answer n m) {A : Fin n → Fin m → ℝ} {c : ℝ≥0} {ε α β : ℝ}
    (hε : 0<ε) (hα : 0≤α) (hβ : 0<β) (hc : 0<c) {k : ℕ} (hk : 0<k)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/β) ≤ (k:ℝ)*ε^2)
    (names : ∀ i, (T i).center = target (T i).design A)
    (hv : ∀ i, 0<proxy (T i).design c)
    (hr : ∀ i, ratio (T i).tolerance (proxy (T i).design c)<1)
    (errors : ∀ i, testError (T i) c ≤ ENNReal.ofReal α)
    (separates : ∀ B, ¬Good B ε x.1 x.2 → ∃ i,
      (T i).tolerance ≤ |target (T i).design B-(T i).center|) :
    pointwise A c ε (α+β) ≤ 2*min
      (∑ i, (T i).length * (1+testError (T i) c)) (sweepLength n m k : ℝ≥0∞) := by
  classical
  by_cases ne : Nonempty ι
  swap
  · letI : IsEmpty ι := not_nonempty_iff.mp ne
    let P : Rule n m := ⟨fun _ _ => default,fun _ _ => true,fun _ _ => x,
      fun _ => measurable_const,fun _ => measurable_const,fun _ => measurable_const⟩
    have safe : globallyCorrect P c ε (α+β) := by
      intro B E
      refine ⟨Filter.Eventually.of_forall (fun _ => ⟨0,rfl⟩),?_⟩
      have he : error P B ε = ∅ := by
        apply Set.Subset.antisymm _ (Set.empty_subset _)
        rintro ω ⟨t,_,bad⟩
        obtain ⟨i,_⟩ := separates B bad
        exact isEmptyElim i
      simp [he]
    apply pointwise_le safe
    intro E
    have cnt (ω : Tape n m) : count P ω=0 := by
      simpa using count_eq_firstStop P ω (T:=0) ⟨rfl,fun j => Fin.elim0 j⟩
    simp [expected,cnt]
  letI := ne
  let e := (Fintype.equivFin ι).symm
  let F (j : ℕ) := T (e ⟨j%Fintype.card ι,Nat.mod_lt _ Fintype.card_pos⟩)
  have eq (j : Fin (Fintype.card ι)) : F j=T (e j) := by simp [F,Nat.mod_eq_of_lt j.isLt]
  have se (B : Fin n → Fin m → ℝ) (ng : ¬Good B ε x.1 x.2) :
      ∃ i : Fin (Fintype.card ι), (F i).tolerance ≤ |target (F i).design B-(F i).center| := by
    obtain ⟨j,hj⟩ := separates B ng
    refine ⟨e.symm j,?_⟩
    rw [eq (e.symm j),e.apply_symm_apply]
    exact hj
  have hh := pointwise_le_tests F (Fintype.card ι) x hε hα hβ hc hk budget
    (fun j => by rw [eq]; exact names _) (fun j => by rw [eq]; exact hv _)
    (fun j => by rw [eq]; exact hr _) (fun j => by rw [eq]; exact errors _) se
  simp only [eq] at hh
  rwa [e.sum_comp (fun i => ((T i).length:ℝ≥0∞)*(1+testError (T i) c))] at hh

end GameUniqueness.EquilibriumCertificates.SerialCertificate
