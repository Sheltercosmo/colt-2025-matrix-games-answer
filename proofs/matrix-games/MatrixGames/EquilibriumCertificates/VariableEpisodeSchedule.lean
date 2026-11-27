import MatrixGames.EquilibriumCertificates.VariableEpisodeLaw

/-! # Running adaptive episodes of unequal lengths on one observation tape

The global policy supplies each local policy with its own observed prefix
and private seed. It stops at the first accepted episode endpoint. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.VaryingEpisodes
open MeasureTheory ProbabilityTheory Set Finset Function Renewal
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ} {A : Fin n→Fin m→ℝ} {c : ℝ≥0}

theorem start_ge {H : ℕ→ℕ} (hp : ∀ j,0<H j) (j : ℕ) : j≤start H j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => have h := hp j; change j+1≤start H j+H j; omega

private theorem slot_exists {H : ℕ→ℕ} (hp : ∀ j,0<H j) (t : ℕ) : ∃ j,t < start H (j+1) :=
  ⟨t,(Nat.lt_succ_self _).trans_le (start_ge hp _)⟩

def locate (H : ℕ→ℕ) (hp : ∀ j,0<H j) (t : ℕ) := Nat.find (slot_exists hp t)

theorem locate_range {H : ℕ→ℕ} (hp : ∀ j,0<H j) (t : ℕ) :
    start H (locate H hp t) ≤ t ∧ t<start H (locate H hp t+1) := by
  refine ⟨?_,Nat.find_spec (slot_exists hp t)⟩
  generalize h : locate H hp t = j
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    exact le_of_not_gt (Nat.find_min (slot_exists hp t) (show j<locate H hp t by omega))

theorem locate_in {H : ℕ→ℕ} (hp : ∀ j,0<H j) {j t : ℕ} (lo : start H j≤t) (hi : t<start H (j+1)) :
    locate H hp t=j := by
  obtain ⟨l,h⟩ := locate_range hp t
  apply le_antisymm
  · by_contra! v; have := start_mono H (show j+1≤locate H hp t from v); omega
  · by_contra! v; have := start_mono H (show locate H hp t+1≤j from v); omega

theorem locate_add {H : ℕ→ℕ} (hp : ∀ j,0<H j) (j : ℕ) {u : ℕ} (hu : u<H j) :
    locate H hp (start H j+u)=j :=
  locate_in hp (Nat.le_add_right _ _) (Nat.add_lt_add_left hu _)

def view (H : ℕ→ℕ) (j l : ℕ) (h : Past) : Past :=
  (seeds h.1 j,fun u => if u<l then h.2 (start H j+u) else 0)

theorem view_m (H : ℕ→ℕ) (j l : ℕ) : Measurable (view H j l) := by
  apply Measurable.prodMk ((seeds_m.eval (a:=j)).comp measurable_fst)
  apply measurable_pi_lambda; intro u
  by_cases h : u<l
  · simpa [h] using (measurable_snd.eval (a:=start H j+u) : Measurable fun h : Past => h.2 (start H j+u))
  · simp only [if_neg h]; exact measurable_const

structure Sequence (n m : ℕ) where
  duration : ℕ→ℕ
  positive : ∀ j,0<duration j
  policy : ℕ→Rule n m
  accept : ℕ→Set Past
  accept_m : ∀ j,MeasurableSet (accept j)
  report : ℕ→Past→Answer n m
  report_m : ∀ j,Measurable (report j)

def rule (S : Sequence n m) : Rule n m where
  cell t h := let j := locate S.duration S.positive t
              let u := t-start S.duration j
              (S.policy j).cell u (view S.duration j u h)
  halt t h := by
    classical
    let j := locate S.duration S.positive (t-1)
    exact if t=start S.duration (j+1) then decide (view S.duration j (S.duration j) h∈S.accept j) else false
  advice t h := let j := locate S.duration S.positive (t-1)
                S.report j (view S.duration j (S.duration j) h)
  cell_m t := ((S.policy _).cell_m _).comp (view_m _ _ _)
  halt_m t := by
    classical
    dsimp only
    split
    · exact (measurable_of_countable (fun p : Prop => decide p)).comp (measurableSet_setOf.mp ((view_m _ _ _) (S.accept_m _)))
    · exact measurable_const
  advice_m t := (S.report_m _).comp (view_m _ _ _)

def record (S : Sequence n m) (j : ℕ) (ω : Tape n m) := atStage (S.policy j) (localTape S.duration j ω) (S.duration j)
theorem record_m (S : Sequence n m) (j : ℕ) : Measurable (record S j) := (measurable_atStage _ _).comp (localTape_m _ _)

private theorem history_future (P : Rule n m) (ω : Tape n m) {l u : ℕ} (hu : l≤u) :
    history P ω l u=0 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [history,Function.update_of_ne (by omega)]; exact ih (by omega)

theorem local_stage (S : Sequence n m) (j : ℕ) (ω : Tape n m) {l : ℕ} (hl : l≤S.duration j) :
    view S.duration j l (atStage (rule S) ω (start S.duration j+l)) =
      atStage (S.policy j) (localTape S.duration j ω) l := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    apply Prod.ext
    · rfl
    funext u
    change (if u<l then history (rule S) ω _ _ else 0)=history (S.policy j) (localTape S.duration j ω) l u
    by_cases ul : u<l
    · have uh : u<S.duration j := ul.trans_le hl
      rw [if_pos ul,history_recorded (rule S) ω (Nat.add_lt_add_left ul _),history_recorded _ _ ul]
      change ω (some (start S.duration j+u,(rule S).cell _ _))=ω (some (start S.duration j+u,_))
      apply congrArg ω; congr 2
      dsimp only [rule]
      rw [locate_add S.positive j uh,Nat.add_sub_cancel_left]
      exact congrArg ((S.policy j).cell u) (ih u ul uh.le)
    · rw [if_neg ul,history_future _ _ (by omega)]

theorem previous {H : ℕ→ℕ} (hp : ∀ j,0<H j) (j : ℕ) :
    locate H hp (start H (j+1)-1)=j := by
  have h := hp j
  apply locate_in hp <;> dsimp only [start] <;> omega

theorem end_stop (S : Sequence n m) (j : ℕ) (ω : Tape n m) :
    stops (rule S) (start S.duration (j+1)) ω ↔ record S j ω ∈ S.accept j := by
  classical
  change (if _ then decide _ else false) = true ↔ _
  simp only [previous S.positive,if_true,decide_eq_true_eq]
  change view S.duration j (S.duration j) (atStage (rule S) ω (start S.duration j+S.duration j))∈_ ↔ _
  rw [local_stage S j ω le_rfl]; rfl

theorem end_advice (S : Sequence n m) (j : ℕ) (ω : Tape n m) :
    (rule S).advice (start S.duration (j+1)) (atStage (rule S) ω (start S.duration (j+1))) =
      S.report j (record S j ω) := by
  change S.report _ (view _ _ _ _) = _
  rw [previous S.positive,show start S.duration (j+1)=start S.duration j+S.duration j from rfl,local_stage S j ω le_rfl]; rfl

theorem stop_end (S : Sequence n m) {t : ℕ} {ω : Tape n m} (h : stops (rule S) t ω) :
    ∃ j,t=start S.duration (j+1) := by
  classical
  change (if _ then decide _ else false)=true at h
  split at h
  · exact ⟨_,by assumption⟩
  · contradiction

private def slotsEquiv (H : ℕ→ℕ) (hp : ∀j,0<H j) : (Σ j, Fin (H j)) ≃ ℕ where
  toFun z := start H z.1+z.2.val
  invFun t := ⟨locate H hp t,⟨t-start H (locate H hp t),by
    obtain ⟨a,b⟩ := locate_range hp t
    change t<start H (locate H hp t)+H (locate H hp t) at b
    omega⟩⟩
  left_inv := by
    rintro ⟨j,u⟩
    dsimp only
    have eq := locate_add hp j u.isLt
    apply Sigma.ext eq
    apply (Fin.heq_ext_iff (congrArg H eq)).2
    change start H j+u.val - start H (locate H hp (start H j+u.val)) = u.val
    rw [eq,Nat.add_sub_cancel_left]
  right_inv t := Nat.add_sub_of_le (locate_range hp t).1

def misses (S : Sequence n m) (j : ℕ) := {ω : Tape n m | ∀ i : Fin j,record S i ω∉S.accept i}

theorem misses_m (S : Sequence n m) (j : ℕ) : MeasurableSet (misses S j) := by
  simp only [misses,setOf_forall]
  exact .iInter fun i => ((record_m S i) (S.accept_m i)).compl

theorem missed (S : Sequence n m) (E : CellLaws A c) (j : ℕ) :
    law E (misses S j) = ∏ i : Fin j, law E {ω | atStage (S.policy i) ω (S.duration i)∉S.accept i} :=
  record_box E S.duration S.policy j (fun i => (S.accept i)ᶜ) (fun i => (S.accept_m i).compl)

theorem after (S : Sequence n m) (E : CellLaws A c) (J : ℕ) (ρ : ℝ≥0∞)
    (rate : ∀ j≥J, law E {ω | atStage (S.policy j) ω (S.duration j)∉S.accept j} ≤ ρ) (l : ℕ) :
    law E (misses S (J+l)) ≤ ρ^l := by
  induction l with
  | zero => simpa using (MeasureTheory.prob_le_one (μ:=law E) (s:=misses S J))
  | succ l ih =>
    rw [missed] at ih ⊢
    rw [show J+(l+1)=(J+l)+1 by omega,Fin.prod_univ_castSucc,pow_succ]
    exact mul_le_mul' ih (rate (J+l) (Nat.le_add_right _ _))

theorem cost_sum (S : Sequence n m) (E : CellLaws A c) :
    expected (rule S) E ≤ ∑' j : ℕ, (S.duration j:ℝ≥0∞)*law E (misses S j) := by
  classical
  let alive := fun (t : ℕ) (ω : Tape n m) => if ∀ j : Fin (t+1),¬stops (rule S) j ω then (1:ℝ≥0∞) else 0
  have per (j : ℕ) (u : Fin (S.duration j)) (ω : Tape n m) : alive (start S.duration j+u) ω ≤
      (misses S j).indicator (fun _ => (1:ℝ≥0∞)) ω := by
    by_cases a : ∀ i : Fin (start S.duration j+u+1), ¬stops (rule S) i ω
    · have good : ω∈misses S j := by
        intro i hi
        have lt : start S.duration (i.val+1)<start S.duration j+u.val+1 := by
          have := start_mono S.duration (show i.val+1≤j from i.isLt); omega
        exact a ⟨_,lt⟩ ((end_stop S i ω).mpr hi)
      simp only [alive,if_pos a,Set.indicator_of_mem good,le_rfl]
    · simp [alive,a]
  have all (ω : Tape n m) : count (rule S) ω ≤
      ∑' j : ℕ, (S.duration j:ℝ≥0∞)*(misses S j).indicator (fun _ => (1:ℝ≥0∞)) ω := by
    change (∑' t,alive t ω) ≤ _
    rw [←(slotsEquiv S.duration S.positive).tsum_eq (fun t => alive t ω),ENNReal.tsum_sigma']
    apply ENNReal.tsum_le_tsum; intro j
    rw [tsum_fintype]
    exact (sum_le_sum (fun u _ => per j u ω)).trans_eq (by simp [nsmul_eq_mul])
  refine (lintegral_mono (μ:=law E) all).trans_eq ?_
  rw [lintegral_tsum (fun j => (measurable_const.mul (measurable_const.indicator (misses_m S j))).aemeasurable)]
  apply tsum_congr; intro j
  rw [lintegral_const_mul _ (measurable_const.indicator (misses_m S j)),lintegral_indicator_const (misses_m S j),one_mul]

theorem dyadic_cost (S : Sequence n m) (E : CellLaws A c) (K J : ℕ)
    (lengths : ∀ j,S.duration j≤3*K*2^j)
    (rate : ∀ j≥J,law E {ω | atStage (S.policy j) ω (S.duration j)∉S.accept j} ≤ (4:ℝ≥0∞)⁻¹) :
    expected (rule S) E ≤ 9*(K:ℝ≥0∞)*2^J := by
  refine (cost_sum S E).trans ?_
  let f := fun j : ℕ => (S.duration j:ℝ≥0∞)*law E (misses S j)
  change (∑' j,f j) ≤ _
  have sep : (∑ i∈range J,f i)+(∑' l : ℕ,f (l+J))=∑' j : ℕ,f j := Summable.sum_add_tsum_nat_add' (f:=f) (k:=J) ENNReal.summable
  refine le_of_eq_of_le sep.symm ?_
  have cost (j) : (S.duration j:ℝ≥0∞)≤3*(K:ℝ≥0∞)*2^j := by exact_mod_cast lengths j
  have early (j) : f j≤3*K*2^j := by
    change (S.duration j:ℝ≥0∞)*law E (misses S j)≤_
    exact (mul_le_mul' (cost j) (MeasureTheory.prob_le_one (μ:=law E) (s:=misses S j))).trans_eq (mul_one _)
  have e (j : ℕ) : ∑ i ∈ range j, (2:ℝ≥0∞)^i ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,pow_succ]; simpa only [mul_two] using add_le_add_right ih ((2:ℝ≥0∞)^j)
  have e1 : ∑ i∈range J,f i ≤ 3*(K:ℝ≥0∞)*2^J := by
    refine (sum_le_sum fun i _ => early i).trans ?_
    rw [←mul_sum]; exact mul_le_mul_left' (e J) _
  have e2 (l : ℕ) : f (l+J) ≤ (3*(K:ℝ≥0∞)*2^J)*((2:ℝ≥0∞)⁻¹)^l := by
    rw [Nat.add_comm]
    refine (mul_le_mul' (cost (J+l)) (after S E J _ rate l)).trans_eq ?_
    rw [pow_add]
    have half : (2:ℝ≥0∞)*4⁻¹=2⁻¹ := by
      apply (ENNReal.toReal_eq_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_mul]
    rw [←half,mul_pow]
    ring
  have late := ENNReal.tsum_le_tsum e2
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv] at late
  refine (add_le_add e1 late).trans_eq ?_
  ring

theorem termination_of_cost (S : Sequence n m) (E : CellLaws A c) (h : expected (rule S) E≠⊤) :
    ∀ᵐ ω ∂law E,∃ t,stops (rule S) t ω := by
  classical
  filter_upwards [ae_lt_top (measurable_count _) h] with ω hc
  by_contra! no
  unfold count at hc
  have each (t : ℕ) : (if ∀ i : Fin (t+1),¬stops (rule S) i ω then (1:ℝ≥0∞) else 0)=1 := if_pos (fun i : Fin (t+1) => no i.val)
  simp_rw [each] at hc
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hc; exact hc.false

theorem one_record (S : Sequence n m) (E : CellLaws A c) (j : ℕ) (D : Set Past) (md : MeasurableSet D) :
    law E (record S j ⁻¹' D)=law E ((fun ω => atStage (S.policy j) ω (S.duration j)) ⁻¹' D) := by
  let s : Fin (j+1)→Set Past := Fin.lastCases D (fun _ => Set.univ)
  have ms i : MeasurableSet (s i) := by
    induction i using Fin.lastCases with
    | last => simpa [s] using md
    | cast i => simp [s]
  have eq : record S j ⁻¹' D={ω | ∀ i : Fin (j+1),record S i ω∈s i} := by
    ext ω
    constructor
    · intro z i; induction i using Fin.lastCases with
      | last => simpa [s] using z
      | cast i => simp [s]
    · intro h; simpa [s] using h (Fin.last j)
  rw [eq]; unfold record
  rw [record_box E S.duration S.policy _ s ms,Fin.prod_univ_castSucc]
  simp [s]

theorem error_sum (S : Sequence n m) (E : CellLaws A c) (ε : ℝ) (b : ℕ→ℝ≥0∞)
    (bad : ∀ j, law E {ω | let h:=atStage (S.policy j) ω (S.duration j)
      h∈S.accept j ∧ ¬Good A ε (S.report j h).1 (S.report j h).2} ≤ b j) :
    law E (error (rule S) A ε) ≤ ∑' j : ℕ,b j := by
  let D := fun j => {h : Past | h∈S.accept j ∧ ¬Good A ε (S.report j h).1 (S.report j h).2}
  have md j : MeasurableSet (D j) := (S.accept_m j).inter (measurable_good A ε (S.report_m j).fst (S.report_m j).snd).compl
  have sub : error (rule S) A ε ⊆ ⋃ j,record S j ⁻¹' D j := by
    rintro ω ⟨t,⟨st,_⟩,no⟩
    obtain ⟨j,eq⟩ := stop_end S st; subst t
    rw [end_advice] at no
    exact mem_iUnion.mpr ⟨j,(end_stop S j ω).mp st,no⟩
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_))
  rw [one_record S E j _ (md j)]; exact bad j

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.VaryingEpisodes
