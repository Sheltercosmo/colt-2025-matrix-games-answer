import MatrixGames.EquilibriumCertificates.AdaptiveGaussianLikelihood
import MatrixGames.EquilibriumCertificates.ScreenedSampling
import MatrixGames.EquilibriumCertificates.RoundedContrastDesign
import Mathlib.MeasureTheory.Function.Floor

/-! # Post-selection estimation of a common row shift

A recommendation can depend on the entire history before augmentation. The
post-selection observation block is evaluated on fresh times, after fixing
that recommendation. Rows with zero weight receive no observations. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Augmentation
open MeasureTheory ProbabilityTheory Real Set
open GameUniqueness.EquilibriumCertificates.BlockContrast
open scoped BigOperators ENNReal NNReal
noncomputable section

variable {n m : ℕ}

def allocation (s : ℝ) (p : Fin n → ℝ) (i : Fin n) : ℕ := ⌈s*p i⌉₊
abbrev Slots (c : Fin n → ℕ) := Σ i, Fin (c i)
abbrev length (c : Fin n → ℕ) := Fintype.card (Slots c)
def capacity (s : ℝ) (n : ℕ) := ⌈s⌉₊+n

private theorem total_one {p : Fin n → ℝ} (hp : IsStrategy p) : totalWeight p = 1 := by
  unfold totalWeight
  simpa only [abs_of_nonneg (hp.1 _)] using hp.2

private theorem copies_eq {p : Fin n → ℝ} (hp : IsStrategy p) (s : ℝ) (i : Fin n) :
    copies p s i = allocation s p i := by simp [copies,allocation,total_one hp,abs_of_nonneg (hp.1 i)]

theorem allocation_cost {s : ℝ} (hs : 0<s) {p : Fin n → ℝ} (hp : IsStrategy p) :
    (length (allocation s p) : ℝ) ≤ s+(Finset.univ.filter (fun i => p i ≠ 0)).card := by
  have H := rounded_cost p hs (show 0<totalWeight p by rw [total_one hp]; norm_num)
  simpa only [Slots,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,copies_eq hp] using H

theorem allocation_le_capacity {s : ℝ} (hs : 0<s) {p : Fin n → ℝ} (hp : IsStrategy p) :
    length (allocation s p) ≤ capacity s n := by
  have c : (Finset.univ.filter (fun i => p i ≠ 0)).card ≤ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have H : (length (allocation s p) : ℝ) ≤ (⌈s⌉₊:ℝ)+(n:ℝ) :=
    (allocation_cost hs hp).trans (add_le_add (Nat.le_ceil s) (by exact_mod_cast c))
  exact_mod_cast H

theorem allocation_variance {s : ℝ} (hs : 0<s) {p : Fin n → ℝ} (hp : IsStrategy p) :
    (∑ i, (p i)^2 / allocation s p i) ≤ 1/s := by
  have H := rounded_variance p hs (show 0<totalWeight p by rw [total_one hp]; norm_num)
  simpa only [total_one hp,one_pow,copies_eq hp] using H

def slotTime (c : Fin n → ℕ) (u : Slots c) : ℕ := Fintype.equivFin _ u

def sampleWeight (p : Fin n → ℝ) (c : Fin n → ℕ) (u : Slots c) : ℝ := p u.1 / c u.1

theorem sample_square (p : Fin n → ℝ) (c : Fin n → ℕ) :
    (∑ u : Slots c, (sampleWeight p c u)^2) = ∑ i, (p i)^2/c i := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c i = 0
  · simp [sampleWeight,h]
  · simp only [sampleWeight,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have : (c i:ℝ) ≠ 0 := by exact_mod_cast h
    field_simp
    ring

theorem slot_weights {s : ℝ} (hs : 0<s) {p : Fin n → ℝ} (hp : IsStrategy p) (θ : Fin n → ℝ) :
    (∑ u : Slots (allocation s p), sampleWeight p (allocation s p) u * θ u.1) = ∑ i, p i*θ i := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : p i = 0
  · simp [sampleWeight,e]
  · have h := copies_positive p hs (show 0<totalWeight p by rw [total_one hp]; norm_num) e
    rw [copies_eq hp] at h
    have ne := (Nat.cast_pos.mpr h : 0<(allocation s p i:ℝ)).ne'
    simp only [sampleWeight,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp

variable [NeZero m]

/-- Potential responses in the first column throughout a fixed future window. -/
def window (H K : ℕ) (ω : Tape n m) (u : Fin K × Fin n) : ℝ := ω (some (H+u.1.val,(u.2,0)))

/-- The empirical baseline after subtracting the known reference row offsets. -/
def estimateFor {K : ℕ} (b p : Fin n → ℝ) (c : Fin n → ℕ) (w : Fin K × Fin n → ℝ) : ℝ :=
  ∑ u : Slots c, sampleWeight p c u *
    ((if h : slotTime c u < K then w (⟨_,h⟩,u.1) else 0) - b u.1)

private theorem to_window {s : ℝ} (hs : 0<s) {p : Fin n → ℝ} (hp : IsStrategy p) (u : Slots (allocation s p)) :
    slotTime (allocation s p) u < capacity s n :=
  (Fintype.equivFin _ u).isLt.trans_le (allocation_le_capacity hs hp)

/-- At every fixed prehistory the first-column estimator has the sub-Gaussian
precision prescribed by its allocation, for every fixed additive row shift. -/
theorem fixed_baseline_tail (A : Fin n → Fin m → ℝ) (θ p : Fin n → ℝ) (hp : IsStrategy p)
    {s d : ℝ} (hs : 0<s) (hd : 0≤d) (H : ℕ) :
    law (gaussianCells (fun i j => A i j + θ i)) {ω |
      d < |estimateFor (fun i => A i 0) p (allocation s p) (window H (capacity s n) ω) - ∑ i, p i*θ i|} ≤
      ENNReal.ofReal (2*exp (-(d^2)*s/2)) := by
  let E := gaussianCells (fun i j => A i j+θ i)
  let c := allocation s p
  let a := sampleWeight p c
  let ix := fun u : Slots c => (some (H+slotTime c u,(u.1,0)) : Index n m)
  let g (u : Slots c) (x : ℝ) := a u*(x-(A u.1 0 + θ u.1))
  have inj : Function.Injective ix := by
    intro u v e
    have eq := Nat.add_left_cancel (congrArg Prod.fst (Option.some.inj e))
    exact (Fintype.equivFin _).injective (Fin.ext eq)
  have hi := ((independent_coordinates E).precomp inj).comp g (fun i => by dsimp [g]; fun_prop)
  have hg (u : Slots c) : HasSubgaussianMGF (fun ω : Tape n m => g u (ω (ix u))) (sqNN (a u)) (law E) := by
    have hg' : HasSubgaussianMGF (g u) (sqNN (a u)) ((law E).map fun ω => ω (ix u)) := by
      rw [marginal_map]
      simpa only [mul_one] using scale_mgf (E.proxy (u.1,0)) (a u)
    exact HasSubgaussianMGF.of_map (μ:=law E) (Y:=fun ω : Tape n m => ω (ix u)) (X:=g u)
      (measurable_pi_apply _).aemeasurable hg'
  let X := fun ω : Tape n m => ∑ u, g u (ω (ix u))
  let v : ℝ≥0 := ∑ u, sqNN (a u)
  have hx : HasSubgaussianMGF X v (law E) := HasSubgaussianMGF.sum_of_iIndepFun hi
    (s:=Finset.univ) (c:=fun u => sqNN (a u)) (fun u _ => hg u)
  have vv : (v:ℝ) ≤ 1/s := by
    change ((∑ u, sqNN (a u) : ℝ≥0):ℝ) ≤ _
    push_cast
    exact (sample_square p c).le.trans (allocation_variance hs hp)
  let upper : ℝ≥0 := ⟨1/s,by positivity⟩
  have hdom : HasSubgaussianMGF X upper (law E) := by
    refine ⟨hx.integrable_exp_mul, fun t => (hx.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
    change (v:ℝ)*t^2/2 ≤ (1/s)*t^2/2
    gcongr
  have sub : {ω | d < |estimateFor (fun i => A i 0) p c (window H (capacity s n) ω) - ∑ i, p i*θ i|} ⊆
      {ω | d ≤ X ω} ∪ {ω | d ≤ -X ω} := by
    intro ω h
    have identity : estimateFor (fun i => A i 0) p c (window H (capacity s n) ω) - (∑ i, p i*θ i) = X ω := by
      unfold estimateFor
      rw [← slot_weights hs hp θ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      dsimp only [c,a,g,ix,window] at *
      rw [dif_pos (to_window hs hp u)]
      ring
    rw [Set.mem_setOf_eq,identity] at h
    rcases lt_abs.mp h with e|e
    · exact Or.inl e.le
    · exact Or.inr (by change d ≤ -X ω; linarith)
  have neg := (scale_mgf hdom (-1)).measure_ge_le hd
  have pos := hdom.measure_ge_le hd
  simp only [sqNN, neg_sq,one_pow,NNReal.coe_mk,NNReal.coe_mul,one_mul,neg_one_mul] at neg
  have F := (measureReal_mono (μ:=law E) sub).trans ((measureReal_union_le _ _).trans (add_le_add pos neg))
  have iden : -d^2/(2*(1/s)) = -(d^2)*s/2 := by field_simp
  simpa only [upper,NNReal.coe_mk,iden,← two_mul,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal F


set_option maxHeartbeats 600000 in
omit [NeZero m] in
private theorem measurable_estimate {K : ℕ} (b : Fin n → ℝ) (s : ℝ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin K × Fin n → ℝ) =>
      estimateFor b z.1 (allocation s z.1) z.2) := by
  have alloc : Measurable (allocation (n:=n) s) := by
    apply measurable_pi_lambda
    intro i
    unfold allocation
    exact (measurable_const.mul (measurable_pi_apply i)).nat_ceil
  let F := fun (u : ((Fin n → ℝ) × (Fin K × Fin n → ℝ)) × (Fin n → ℕ)) =>
    estimateFor b u.1.1 u.2 u.1.2
  have FM : Measurable F := by
    apply measurable_from_prod_countable
    intro c
    dsimp only [F,estimateFor]
    apply Finset.measurable_sum
    intro u _
    have w : Measurable (fun z : (Fin n → ℝ) × (Fin K × Fin n → ℝ) => sampleWeight z.1 c u) :=
      ((measurable_pi_apply _).comp measurable_fst).div_const _
    by_cases h : slotTime c u < K
    · simp only [dif_pos h]
      exact w.mul (((measurable_pi_apply _).comp measurable_snd).sub_const _)
    · simp only [dif_neg h]
      exact w.mul measurable_const
  exact FM.comp (measurable_id.prodMk (alloc.comp measurable_fst))

private theorem measurable_window (H K : ℕ) :
    Measurable (window (n:=n) (m:=m) H K) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

/-- Probability bound on every measurable event of the pre-augmentation
history. This gives the conditional tail for every history-selected strategy
and every shift, without charging for the size of the set of recommendations. -/
theorem adaptive_baseline_tail (P : Rule n m) (A : Fin n → Fin m → ℝ) (θ : Fin n → ℝ)
    (plan : Past → Fin n → ℝ) (meas : Measurable plan) (valid : ∀ x, IsStrategy (plan x))
    {s d : ℝ} (hs : 0<s) (hd : 0≤d) (H : ℕ) (S : Set Past) (hmS : MeasurableSet S) :
    let E := gaussianCells (fun i j => A i j+θ i)
    law E {ω | atStage P ω H ∈ S ∧
      let p := plan (atStage P ω H)
      d < |estimateFor (fun i => A i 0) p (allocation s p) (window H (capacity s n) ω) - ∑ i, p i*θ i|} ≤
      (law E) ((fun ω => atStage P ω H) ⁻¹' S) * ENNReal.ofReal (2*exp (-(d^2)*s/2)) := by
  let K := capacity s n
  let E := gaussianCells (fun i j => A i j+θ i)
  let U := (law E).map (fun ω => atStage P ω H)
  let V := (law E).map (window H K)
  let ev := fun z : Past × (Fin K × Fin n → ℝ) =>
    estimateFor (fun i => A i 0) (plan z.1) (allocation s (plan z.1)) z.2 - ∑ i, plan z.1 i*θ i
  let D := {z : Past × (Fin K × Fin n → ℝ) | z.1∈S ∧ d < |ev z|}
  have mD : MeasurableSet D := by
    have me : Measurable ev := ((measurable_estimate (K:=K) (fun i => A i 0) s).comp
      ((meas.comp measurable_fst).prodMk measurable_snd)).sub (by fun_prop)
    exact (measurable_fst hmS).inter (measurableSet_lt measurable_const me.abs)
  have joint : (law E).map (fun ω => (atStage P ω H,window H K ω)) = U.prod V := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (measurable_atStage P H).aemeasurable
      (measurable_window H K).aemeasurable).mp
    exact past_independent_window P E H (fun u : Fin K × Fin n => H+u.1.val)
      (fun u => (u.2,0)) (fun _ => Nat.le_add_right _ _)
  have sec (x : Past) : V (Prod.mk x ⁻¹' D) ≤ S.indicator (fun _ => ENNReal.ofReal (2*exp (-(d^2)*s/2))) x := by
    classical
    have mx : MeasurableSet (Prod.mk x ⁻¹' D) := (measurable_const.prodMk measurable_id) mD
    unfold V
    rw [Measure.map_apply (measurable_window H K) mx]
    by_cases e : x ∈ S
    · rw [Set.indicator_of_mem e]
      refine (measure_mono (fun ω h => h.2)).trans ?_
      exact fixed_baseline_tail A θ (plan x) (valid x) hs hd H
    · rw [Set.indicator_of_not_mem e]
      have q : window (n:=n) (m:=m) H K ⁻¹' (Prod.mk x ⁻¹' D) = ∅ :=
        Set.eq_empty_of_forall_not_mem (fun _ z => e z.1)
      simp [q]
  change law E ((fun ω => (atStage P ω H,window H K ω)) ⁻¹' D) ≤ _
  rw [← Measure.map_apply ((measurable_atStage P H).prodMk (measurable_window H K)) mD,
    joint,Measure.prod_apply mD]
  refine (lintegral_mono sec).trans_eq ?_
  rw [lintegral_indicator hmS,lintegral_const,Measure.restrict_apply_univ,
    show U S = law E ((fun ω => atStage P ω H) ⁻¹' S) from
      Measure.map_apply (measurable_atStage P H) hmS,mul_comm]

/-- The numerical form used by the lower bound with radius r/4. -/
theorem baseline_delta_bound {s r δ : ℝ} (hδ : 0<δ)
    (budget : Real.log (2000/δ^3) ≤ r^2*s/32) :
    2*Real.exp (-(r/4)^2*s/2) ≤ (1/1000)*δ^3 := by
  have hp : 0 < 2000/δ^3 := by positivity
  have h := Real.exp_le_exp.mpr (neg_le_neg budget)
  rw [Real.exp_neg (Real.log _),Real.exp_log hp] at h
  calc
    _ = 2*Real.exp (-(r^2*s/32)) := by congr 2; ring
    _ ≤ 2*(2000/δ^3)⁻¹ := by linarith
    _ = _ := by field_simp; ring


theorem measurable_allocation (s : ℝ) : Measurable (allocation (n:=n) s) := by
  exact measurable_pi_lambda _ (fun i => (measurable_const.mul (measurable_pi_apply i)).nat_ceil)

variable [NeZero n]

/-- The chronological order of the finite dependent set of row copies. -/
def scheduledRow (c : Fin n → ℕ) (j : ℕ) : Fin n :=
  if h : j < length c then ((Fintype.equivFin (Slots c)).symm ⟨j,h⟩).1 else 0

private theorem scheduled_slot (c : Fin n → ℕ) (u : Slots c) : scheduledRow c (slotTime c u) = u.1 := by
  unfold scheduledRow slotTime
  rw [dif_pos (Fintype.equivFin _ u).isLt]
  exact congrArg Sigma.fst ((Fintype.equivFin _).symm_apply_apply u)

/-- Continue the original rule's observation history to a fixed cap. Choose
the saved recommendation from this history, query exactly the allocated copies
in the first column, and stop with that saved recommendation. -/
def augmentedRule (P : Rule n m) (H : ℕ) (s : ℝ) (report : Past → Answer n m)
    (hr : Measurable report) : Rule n m where
  cell t := if t<H then P.cell t else fun x =>
    (scheduledRow (allocation s (report (pastPrefix H x)).1) (t-H),0)
  halt t := fun x => decide (t = H+length (allocation s (report (pastPrefix H x)).1))
  advice _ x := report (pastPrefix H x)
  cell_m t := by
    split
    · exact P.cell_m t
    · apply Measurable.prodMk _ measurable_const
      exact (measurable_of_countable (f := fun c : Fin n → ℕ => scheduledRow c (t-H))).comp
        ((measurable_allocation s).comp (measurable_fst.comp (hr.comp (measurable_pastPrefix H))))
  halt_m t := (measurable_of_countable (f := fun c : Fin n → ℕ => decide (t=H+length c))).comp
    ((measurable_allocation s).comp (measurable_fst.comp (hr.comp (measurable_pastPrefix H))))
  advice_m _ := hr.comp (measurable_pastPrefix H)

private theorem augmented_cell (P : Rule n m) (H : ℕ) (s : ℝ) (report : Past → Answer n m)
    (hr : Measurable report) (t : ℕ) : (augmentedRule P H s report hr).cell t =
    if t<H then P.cell t else fun x => (scheduledRow (allocation s (report (pastPrefix H x)).1) (t-H),0) := rfl

theorem augmented_stage (P : Rule n m) (H : ℕ) (s : ℝ) (report : Past → Answer n m)
    (hr : Measurable report) (ω : Tape n m) (t : ℕ) (ht : t≤H) :
    atStage (augmentedRule P H s report hr) ω t = atStage P ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have p := ih (by omega)
    have hist := congrArg Prod.snd p
    change history (augmentedRule P H s report hr) ω t = history P ω t at hist
    unfold atStage
    congr 1
    simp only [history,augmented_cell,if_pos (by omega : t<H),hist]

/-- Total physical number of queries, including the initial H observations. -/
def totalQueries (P : Rule n m) (H : ℕ) (s : ℝ) (report : Past → Answer n m) (ω : Tape n m) :=
  H + length (allocation s (report (atStage P ω H)).1)

theorem augmented_stops (P : Rule n m) (H : ℕ) (s : ℝ) (report : Past → Answer n m)
    (hr : Measurable report) (ω : Tape n m) (t : ℕ) :
    stops (augmentedRule P H s report hr) t ω ↔ t=totalQueries P H s report ω := by
  change decide (t=H+length (allocation s (report (pastPrefix H (atStage _ ω t))).1)) = true ↔ _
  rw [decide_eq_true_eq]
  by_cases ht : H≤t
  · rw [stage_prefix _ _ ht,augmented_stage P H s report hr ω H le_rfl]
    rfl
  · unfold totalQueries
    constructor <;> intro e <;> omega

theorem augmented_firstStop (P : Rule n m) (H : ℕ) (s : ℝ) (report : Past → Answer n m)
    (hr : Measurable report) (ω : Tape n m) :
    firstStop (augmentedRule P H s report hr) (totalQueries P H s report ω) ω := by
  exact ⟨(augmented_stops P H s report hr ω _).2 rfl,
    fun j hx => (Nat.ne_of_lt j.isLt) ((augmented_stops P H s report hr ω _).1 hx)⟩

/-- This statistic uses only the observed report-time history. -/
def reportedBaseline (H : ℕ) (s : ℝ) (b : Fin n → ℝ) (report : Past → Answer n m) (x : Past) : ℝ :=
  let p := (report (pastPrefix H x)).1
  let c := allocation s p
  ∑ u : Slots c, sampleWeight p c u * (x.2 (H + slotTime c u) - b u.1)

set_option maxHeartbeats 600000 in
omit [NeZero m] [NeZero n] in
/-- The estimator is a measurable observable of a stopped history. -/
theorem measurable_reportedBaseline (H : ℕ) (s : ℝ) (b : Fin n → ℝ) (report : Past → Answer n m)
    (hr : Measurable report) : Measurable (reportedBaseline H s b report) := by
  let p := fun x : Past => (report (pastPrefix H x)).1
  have mp : Measurable p := measurable_fst.comp (hr.comp (measurable_pastPrefix H))
  let F := fun z : Past × (Fin n → ℕ) => ∑ u : Slots z.2, sampleWeight (p z.1) z.2 u *
    (z.1.2 (H+slotTime z.2 u)-b u.1)
  have mf : Measurable F := by
    apply measurable_from_prod_countable
    intro c
    dsimp only [F]
    apply Finset.measurable_sum
    intro u _
    exact ((mp.eval (a:=u.1)).div_const _).mul
      (((measurable_pi_apply _).comp measurable_snd).sub_const _)
  exact mf.comp (measurable_id.prodMk ((measurable_allocation s).comp mp))

/-- The physical query count of the augmented rule satisfies the deterministic
bound on every tape, and the reported pair is exactly the one chosen at the cap. -/
theorem augmented_cost_and_report (P : Rule n m) (H : ℕ) {s : ℝ} (hs : 0<s)
    (report : Past → Answer n m) (hr : Measurable report) (valid : ∀ x, IsStrategy (report x).1)
    (ω : Tape n m) :
    let Q := augmentedRule P H s report hr
    let N := totalQueries P H s report ω
    count Q ω = (N:ℝ≥0∞) ∧ N ≤ H+capacity s n ∧ Q.advice N (atStage Q ω N) = report (atStage P ω H) := by
  refine ⟨count_eq_firstStop _ _ (augmented_firstStop P H s report hr ω),
    Nat.add_le_add_left (allocation_le_capacity hs (valid _)) H,?_⟩
  change report (pastPrefix H (atStage _ ω (totalQueries P H s report ω))) = _
  have hN : H ≤ totalQueries P H s report ω := Nat.le_add_right H _
  rw [stage_prefix _ _ hN,augmented_stage P H s report hr ω H le_rfl]

theorem observable_estimate_at_later_stage (P : Rule n m) (H : ℕ) {s : ℝ} (hs : 0<s) (b : Fin n → ℝ)
    (report : Past → Answer n m) (hr : Measurable report) (valid : ∀ x, IsStrategy (report x).1)
    (ω : Tape n m) (t : ℕ) (le : totalQueries P H s report ω ≤ t) :
    reportedBaseline H s b report (atStage (augmentedRule P H s report hr) ω t) =
      let p := (report (atStage P ω H)).1
      estimateFor b p (allocation s p) (window H (capacity s n) ω) := by
  let Q := augmentedRule P H s report hr
  let p := (report (atStage P ω H)).1
  let c := allocation s p
  have hN : H≤t := (Nat.le_add_right H _).trans le
  change reportedBaseline H s b report (atStage Q ω t) = estimateFor b p c _
  unfold reportedBaseline
  rw [stage_prefix _ _ hN,augmented_stage P H s report hr ω H le_rfl]
  unfold estimateFor
  apply Finset.sum_congr rfl
  intro u _
  have hu : slotTime c u < length c := (Fintype.equivFin _ u).isLt
  have ht : H+slotTime c u<t := (Nat.add_lt_add_left hu H).trans_le le
  have he := Nat.le_add_right H (slotTime c u)
  change sampleWeight p c u * (history Q ω t (H+slotTime c u)-b u.1) = _
  rw [history_recorded Q ω ht]
  rw [show Q.cell (H+slotTime c u) (atStage Q ω (H+slotTime c u)) = (u.1,0) by
    rw [augmented_cell,if_neg (not_lt.mpr he),stage_prefix _ _ he,
      augmented_stage P H s report hr ω H le_rfl,Nat.add_sub_cancel_left]
    exact Prod.ext (scheduled_slot c u) rfl]
  rw [dif_pos (to_window hs (valid _) u)]
  rfl

theorem observable_estimate_eq (P : Rule n m) (H : ℕ) {s : ℝ} (hs : 0<s) (b : Fin n → ℝ)
    (report : Past → Answer n m) (hr : Measurable report) (valid : ∀ x, IsStrategy (report x).1)
    (ω : Tape n m) :
    reportedBaseline H s b report (atStage (augmentedRule P H s report hr) ω (totalQueries P H s report ω)) =
      let p := (report (atStage P ω H)).1
      estimateFor b p (allocation s p) (window H (capacity s n) ω) :=
  observable_estimate_at_later_stage P H hs b report hr valid ω _ le_rfl

/-- The C2 estimate on the actual augmented trajectory, conditional on every
measurable pre-augmentation event in the original experiment. -/
theorem augmented_C2 (P : Rule n m) (H : ℕ) (A : Fin n → Fin m → ℝ) (θ : Fin n → ℝ)
    (report : Past → Answer n m) (hr : Measurable report) (valid : ∀ x, IsStrategy (report x).1)
    {s r δ : ℝ} (hs : 0<s) (hradius : 0≤r) (hδ : 0<δ)
    (budget : Real.log (2000/δ^3) ≤ r^2*s/32) (S : Set Past) (hmS : MeasurableSet S) :
    let E := gaussianCells (fun i j => A i j+θ i)
    let Q := augmentedRule P H s report hr
    law E {ω | atStage P ω H ∈ S ∧ r/4 < |reportedBaseline H s (fun i => A i 0) report
      (atStage Q ω (totalQueries P H s report ω)) - ∑ i, (report (atStage P ω H)).1 i*θ i|} ≤
      (law E) ((fun ω => atStage P ω H) ⁻¹' S) * ENNReal.ofReal ((1/1000)*δ^3) := by
  simp only [observable_estimate_eq P H hs _ report hr valid]
  exact (adaptive_baseline_tail P A θ _ (measurable_fst.comp hr) valid hs
    (show 0≤r/4 by positivity) H S hmS).trans
    (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (baseline_delta_bound hδ budget)) _)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Augmentation
