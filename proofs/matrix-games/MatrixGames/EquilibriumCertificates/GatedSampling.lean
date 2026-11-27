import MatrixGames.EquilibriumCertificates.AdaptiveExperiment

/-! Private-seed thinning inside the adaptive query model. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

variable {n m : ℕ} [NeZero n] [NeZero m]
variable {A : Fin n → Fin m → ℝ} {c : ℝ≥0}

private def gate (r : ℝ) : Set (Tape n m) :=
  (fun ω => ω none) ⁻¹' Set.Ioc 0 r

omit [NeZero n] [NeZero m] in
private theorem gate_measure (E : CellLaws A c) {r : ℝ} (hr : r≤1) :
    law E (gate r) = ENNReal.ofReal r := by
  unfold gate
  rw [← Measure.map_apply (measurable_pi_apply _) measurableSet_Ioc, marginal_map, distribution,
    Measure.restrict_apply measurableSet_Ioc]
  rw [Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hr), Real.volume_Ioc, sub_zero]

omit [NeZero n] [NeZero m] in
private theorem gate_m (r : ℝ) : MeasurableSet (gate (n:=n) (m:=m) r) :=
  (measurable_pi_apply _) measurableSet_Ioc

noncomputable def gatedSweep (k : ℕ) (r : ℝ) : Rule n m where
  cell := (sweep k).cell
  halt t h := if h.1 ∈ Set.Ioc 0 r then (sweep (n:=n) (m:=m) k).halt t h else true
  advice := (sweep k).advice
  cell_m := (sweep k).cell_m
  halt_m t := ((sweep (n:=n) (m:=m) k).halt_m t).ite (measurable_fst measurableSet_Ioc) measurable_const
  advice_m := (sweep k).advice_m

private theorem same_history (k : ℕ) (r : ℝ) (ω : Tape n m) (t : ℕ) :
    history (gatedSweep k r) ω t = history (sweep k) ω t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [history]; rw [ih]; rfl

private theorem run_stops (k : ℕ) {r : ℝ} {ω : Tape n m} (h : ω∈gate r) (t : ℕ) :
    stops (gatedSweep k r) t ω ↔ stops (sweep k) t ω := by
  change ω none ∈ Set.Ioc 0 r at h
  simp only [stops,atStage,same_history]
  exact iff_of_eq (congrArg (· = true) (if_pos h))

private theorem skip_stops (k : ℕ) {r : ℝ} {ω : Tape n m} (h : ω∉gate r) (t : ℕ) :
    stops (gatedSweep k r) t ω := by
  change ω none ∉ Set.Ioc 0 r at h
  simp only [stops,atStage,same_history,gatedSweep,if_neg h]

theorem gated_count (k : ℕ) (r : ℝ) (ω : Tape n m) :
    count (gatedSweep k r) ω =
      (gate r).indicator (fun _ => (sweepLength n m k : ℝ≥0∞)) ω := by
  classical
  by_cases h : ω ∈ gate r
  · rw [Set.indicator_of_mem h,← sweep_count k ω]
    simp only [count,run_stops k h]
  · rw [Set.indicator_of_not_mem h]
    simp only [count]
    apply ENNReal.tsum_eq_zero.mpr
    intro t
    apply if_neg
    intro absurd
    exact absurd ⟨0, Nat.zero_lt_succ t⟩ (skip_stops k h 0)

theorem gated_expected (E : CellLaws A c) (k : ℕ) {r : ℝ} (hr : r≤1) :
    expected (gatedSweep k r) E = ENNReal.ofReal r * (n*m*k : ℕ) := by
  simp only [expected, gated_count, lintegral_indicator (gate_m r), lintegral_const,
    Measure.restrict_apply_univ, gate_measure E hr, sweepLength_eq, mul_comm]

private abbrev D (n m k : ℕ) := Cell n m × Fin k
private noncomputable def index (k : ℕ) (z : D n m k) : Index n m :=
  some ((slot k z.1 z.2 : ℕ),z.1)

omit [NeZero n] [NeZero m] in
private theorem independent_seed_block (E : CellLaws A c) (k : ℕ) :
    IndepFun (fun ω : Tape n m => ω none)
      (fun ω : Tape n m => fun z : D n m k => ω (index k z)) (law E) := by
  classical
  let S : Finset (Index n m) := {none}
  let T : Finset (Index n m) := Finset.univ.image (index (n:=n) (m:=m) k)
  have hs : none ∈ S := Finset.mem_singleton_self _
  have ht (z) : index k z ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have disj : Disjoint S T := by simp [S,T,index,Finset.disjoint_left]
  have hi := (independent_coordinates E).indepFun_finset S T disj (fun i => measurable_pi_apply i)
  exact hi.comp (measurable_pi_apply (⟨none,hs⟩ : S))
    (measurable_pi_lambda _ fun z => measurable_pi_apply (⟨index k z,ht z⟩ : T))

private noncomputable def blockBoard (k : ℕ) (v : D n m k → ℝ) (i : Fin n) (j : Fin m) :=
  (∑ u : Fin k, v ((i,j),u))/k

private def badBlock (A : Fin n → Fin m → ℝ) (ε : ℝ) (k : ℕ) : Set (D n m k → ℝ) :=
  {v | ¬Good A ε (Selector.p (blockBoard k v)) (Selector.q (blockBoard k v))}

omit [NeZero n] [NeZero m] in
theorem measurable_good {Ω : Type*} [MeasurableSpace Ω] (A : Fin n → Fin m → ℝ)
    (ε : ℝ) {p : Ω → Fin n → ℝ} {q : Ω → Fin m → ℝ} (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | Good A ε (p x) (q x)} := by
  unfold Good IsStrategy
  simp only [Set.setOf_and,Set.setOf_forall]
  refine (((MeasurableSet.iInter fun i => measurableSet_le measurable_const (hp.eval (a:=i))).inter
    (measurableSet_eq_fun (by fun_prop) measurable_const)).inter
    (((MeasurableSet.iInter fun j => measurableSet_le measurable_const (hq.eval (a:=j))).inter
      (measurableSet_eq_fun (by fun_prop) measurable_const)).inter ?_))
  unfold baseline rowPay colPay
  exact (MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const).inter
    (MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const)

omit [NeZero n] [NeZero m] in
private theorem badBlock_m (A : Fin n → Fin m → ℝ) (ε : ℝ) (k : ℕ) :
    MeasurableSet (badBlock A ε k) := by
  have hm : Measurable (blockBoard (n:=n) (m:=m) k) := by unfold blockBoard; fun_prop
  exact (measurable_good A ε (Selector.measurable_p.comp hm) (Selector.measurable_q.comp hm)).compl

private theorem sweep_error_eq (A : Fin n → Fin m → ℝ) (ε : ℝ) (k : ℕ) :
    error (sweep k) A ε = (fun ω z => ω (index k z)) ⁻¹' badBlock A ε k := by
  ext ω
  have hbad (t : ℕ) (h : stops (sweep k) t ω) :
      (¬Good A ε ((sweep (n:=n) (m:=m) k).advice t (atStage (sweep k) ω t)).1
                 ((sweep (n:=n) (m:=m) k).advice t (atStage (sweep k) ω t)).2) ↔
      ω ∈ (fun ω z => ω (index k z)) ⁻¹' badBlock A ε k := by
    rw [(sweep_stops k t ω).mp h]
    change (¬Good A ε (Selector.p (boardFromPast (n:=n) (m:=m) k
      (atStage (sweep k) ω (sweepLength n m k)))) (Selector.q (boardFromPast (n:=n) (m:=m) k
      (atStage (sweep k) ω (sweepLength n m k))))) ↔ _
    rw [sweep_board_eq]
    rfl
  constructor
  · rintro ⟨t,ht,bad⟩
    exact (hbad t ht.1).mp bad
  · intro h
    let N := sweepLength n m k
    have hs : stops (sweep k) N ω := (sweep_stops ..).mpr rfl
    exact ⟨N,⟨hs,fun j h' => (Nat.ne_of_lt j.isLt) ((sweep_stops ..).mp h')⟩,(hbad N hs).mpr h⟩

/-- The gate is independent of the error of the unthinned sweep. -/
theorem gate_inter_error (E : CellLaws A c) (k : ℕ) (ε r : ℝ) :
    law E (gate r ∩ error (sweep k) A ε) =
      law E (gate r) * law E (error (sweep k) A ε) := by
  rw [sweep_error_eq]
  exact (indepFun_iff_measure_inter_preimage_eq_mul.mp (independent_seed_block E k))
    _ _ measurableSet_Ioc (badBlock_m A ε k)


private theorem gated_error_subset (A : Fin n → Fin m → ℝ) (ε r : ℝ) (k : ℕ) :
    error (gatedSweep k r) A ε ⊆ (gate r)ᶜ ∪ (gate r ∩ error (sweep k) A ε) := by
  rintro ω ⟨t,⟨ht,earlier⟩,bad⟩
  by_cases h : ω ∈ gate r
  · refine Or.inr ⟨h,t,⟨(run_stops k h t).mp ht, fun j hj =>
      earlier j ((run_stops k h j).mpr hj)⟩,?_⟩
    change ¬ Good A ε (((sweep (n:=n) (m:=m) k).advice t
        (ω none, history (gatedSweep k r) ω t)).1)
      (((sweep (n:=n) (m:=m) k).advice t (ω none,history (gatedSweep k r) ω t)).2) at bad
    rw [same_history] at bad
    exact bad
  · exact Or.inl h

/-- The algorithm stops immediately except on a set of private seeds of length r.
Conditional on that set the entire sweep retains its original error bound. -/
theorem gated_global {k : ℕ} (hk : 0<k) {ε δ r : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (hc : 0<c) (hr : 0≤r) (hr1 : r≤1)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/δ) ≤ (k:ℝ)*ε^2) :
    globallyCorrect (n:=n) (m:=m) (gatedSweep k r) c ε (1-r*(1-δ)) := by
  intro B E
  refine ⟨Filter.Eventually.of_forall fun ω => ⟨sweepLength n m k,?_⟩,?_⟩
  · by_cases h : ω∈gate r
    · exact (run_stops k h _).mpr ((sweep_stops ..).mpr rfl)
    · exact skip_stops k h _
  · have hmain := (sweep_global (n:=n) (m:=m) hk hε hδ hc budget B E).2
    apply (measure_mono (gated_error_subset B ε r k)).trans
    apply (measure_union_le _ _).trans
    rw [measure_compl (gate_m r) (measure_ne_top _ _), measure_univ, gate_inter_error,
      gate_measure E hr1]
    refine (add_le_add_left (mul_le_mul_left' hmain _) _).trans ?_
    rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hr1) (mul_nonneg hr hδ.le)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- A single globally correct rule is charged the worst expected cost over
every unrestricted board and every admissible cell law. -/
noncomputable def minimax (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ P : {P : Rule n m // globallyCorrect P c ε δ},
    ⨆ (B : Fin n → Fin m → ℝ) (E : CellLaws B c), expected P.1 E

theorem minimax_le_gated {k : ℕ} (hk : 0<k) {ε δ r : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (hc : 0<c) (hr : 0≤r) (hr1 : r≤1)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/δ) ≤ (k:ℝ)*ε^2) :
    minimax n m c ε (1-r*(1-δ)) ≤ ENNReal.ofReal r * (n*m*k : ℕ) := by
  refine (iInf_le _ ⟨gatedSweep k r,gated_global hk hε hδ hc hr hr1 budget⟩).trans ?_
  exact iSup_le fun B => iSup_le fun E => (gated_expected E k hr1).le

omit [NeZero n] [NeZero m] in
/-- Every known matrix can favor the same gated sweep in the pointwise infimum. -/
theorem pointwise_le_minimax (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) :
    pointwise A c ε δ ≤ minimax n m c ε δ := by
  refine le_iInf fun P => ?_
  exact (iInf_le _ P).trans (le_iSup (fun B => ⨆ E : CellLaws B c, expected P.1 E) A)

/-- Concrete unrestricted two-by-two games, unit precision and unit noise.
The explicit procedure makes 512 queries on the run branch and zero on the
other branch. Its worst expected budget vanishes with the required success. -/
theorem two_by_two_rare_success {α : ℝ} (ha : 0≤α) (ha' : α≤1/2) :
    minimax 2 2 1 1 (1-α) ≤ ENNReal.ofReal (1024*α) := by
  have hn := Real.log_le_sub_one_of_pos (by norm_num : 0 < (16:ℝ))
  have hb : 8*(((1:ℝ≥0):ℝ))*Real.log (2*(2:ℝ)*2/(1/2)) ≤ (128:ℝ)*(1:ℝ)^2 := by
    norm_num at hn ⊢
    linarith
  have h := minimax_le_gated (n:=2) (m:=2) (k:=128) (c:=1) (ε:=1) (δ:=1/2) (r:=2*α)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) hb
  rw [show 1-2*α*(1-1/2:ℝ)=1-α by ring] at h
  convert h using 1
  rw [show 1024*α=(2*α)*512 by ring, ENNReal.ofReal_mul (by positivity)]
  norm_num

/-- The unrestricted-confidence minimax cannot carry a positive coverage floor
even when the matrix dimensions, noise proxy and error tolerance are fixed. -/
theorem no_confidence_independent_minimax_floor :
    ¬∃ b : ℝ, 0<b ∧ ∀ δ : ℝ, 0<δ → δ<1 → ENNReal.ofReal b ≤ minimax 2 2 1 1 δ := by
  rintro ⟨b,hb,H⟩
  let α := min (1/4 : ℝ) (b/2048)
  have hpos : 0<α := lt_min (by norm_num) (by positivity)
  have hsmall : α≤1/4 := min_le_left .. 
  have hcost : 1024*α < b := by linarith [min_le_right (1/4 : ℝ) (b/2048)]
  have h := (H (1-α) (by linarith) (by linarith)).trans (two_by_two_rare_success hpos.le (by linarith))
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hcost)) h

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
