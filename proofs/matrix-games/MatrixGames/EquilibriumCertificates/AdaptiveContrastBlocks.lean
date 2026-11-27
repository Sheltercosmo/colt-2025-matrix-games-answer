import MatrixGames.EquilibriumCertificates.GaussianAugmentation
import MatrixGames.EquilibriumCertificates.WeightedBlockContrast

/-! # Post-selection estimation by a fresh linear contrast -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set BlockContrast
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m K : ℕ} {A : Fin n → Fin m → ℝ} {c : ℝ≥0}

/-- All coefficients and cell choices are fixed by the history at the
beginning of a block. -/
structure LinearBatch (n m K : ℕ) where
  cell : Past → Fin K → Cell n m
  weight : Past → Fin K → ℝ
  cell_m : Measurable cell
  weight_m : Measurable weight

def LinearBatch.score (b : LinearBatch n m K) (A : Fin n → Fin m → ℝ) (h : Past) :=
  ∑ i, b.weight h i * A (b.cell h i).1 (b.cell h i).2

def LinearBatch.readout (b : LinearBatch n m K) (H : ℕ) (h : Past) : ℝ :=
  ∑ i, b.weight (pastPrefix H h) i * h.2 (H+i.val)

theorem LinearBatch.measurable_readout (b : LinearBatch n m K) (H : ℕ) : Measurable (b.readout H) := by
  unfold readout
  exact Finset.measurable_sum _ fun i _ => ((b.weight_m.comp (measurable_pastPrefix H)).eval).mul measurable_snd.eval

private def freshWindow (H K : ℕ) (ω : Tape n m) (u : Fin K × Cell n m) := ω (some (H+u.1.val,u.2))

private theorem measurable_freshWindow (H K : ℕ) : Measurable (freshWindow (n:=n) (m:=m) H K) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

private def evaluateBatch (b : LinearBatch n m K) (h : Past) (W : Fin K × Cell n m → ℝ) :=
  ∑ i, b.weight h i * W (i,b.cell h i)

private theorem fixed_batch_tail (b : LinearBatch n m K) (E : CellLaws A c) (h : Past) (H : ℕ)
    {v : ℝ≥0} (vp : 0<v) (bound : ∑ i,sqNN (b.weight h i)*c ≤ v) {d : ℝ} (dp : 0<d) :
    law E {ω | d < |evaluateBatch b h (freshWindow H K ω)-b.score A h|} ≤ ENNReal.ofReal (2*exp (-d^2/(2*v))) := by
  let block : Design n m K := ⟨b.cell h,b.weight h,H⟩
  have H' := weighted_tail_at block E (d:=3*d) (mul_pos (by norm_num) dp) bound vp 0
  have az (ω : Tape n m) : SequentialContrast.average (read block) 0 ω = read block 0 ω := by
    simp [SequentialContrast.average,Fin.sum_univ_succ]
  have re (ω : Tape n m) : read block 0 ω=evaluateBatch b h (freshWindow H K ω) := by
    simp only [BlockContrast.read,block,addr,evaluateBatch,freshWindow,Nat.zero_mul,Nat.add_zero]
  simpa only [az,re,Finset.univ_unique,Finset.sum_singleton,Fin.default_eq_zero,
    zero_add,Nat.cast_one,div_one,SequentialContrast.ratio,pow_one,show 3*d/3=d by ring,
    Fin.sum_univ_one,Fin.val_zero,LinearBatch.score,target,block] using H'

/-- Conditional sub-Gaussian confidence for a newly sampled contrast under
all permitted entry distributions. The event S may be any measurable event
of the selection history. -/
theorem conditional_batch_tail (P : Rule n m) (b : LinearBatch n m K) (E : CellLaws A c) (H : ℕ)
    {v : ℝ≥0} (vp : 0<v) (bound : ∀ h, ∑ i,sqNN (b.weight h i)*c ≤ v) {d : ℝ} (dp : 0<d)
    (S : Set Past) (mS : MeasurableSet S) :
    law E {ω | let h := atStage P ω H; h∈S ∧ d < |evaluateBatch b h (freshWindow H K ω)-b.score A h|} ≤
      law E ((fun ω => atStage P ω H) ⁻¹' S) * ENNReal.ofReal (2*exp (-d^2/(2*v))) := by
  let U := (law E).map (fun ω => atStage P ω H)
  let V := (law E).map (freshWindow (n:=n) (m:=m) H K)
  let D := {z : Past × (Fin K × Cell n m → ℝ) | z.1∈S ∧ d < |evaluateBatch b z.1 z.2 - b.score A z.1|}
  have mA (i : Fin K) : Measurable (fun z : Past × (Fin K × Cell n m → ℝ) => A (b.cell z.1 i).1 (b.cell z.1 i).2) :=
    (measurable_of_countable (f:=fun a : Cell n m => A a.1 a.2)).comp ((b.cell_m.eval).comp measurable_fst)
  have mW (i : Fin K) : Measurable (fun z : Past × (Fin K × Cell n m → ℝ) => z.2 (i,b.cell z.1 i)) := by
    have ev : Measurable (fun z : (Fin K × Cell n m → ℝ) × Cell n m => z.1 (i,z.2)) :=
      measurable_from_prod_countable fun a => (measurable_pi_apply (i,a) : Measurable (fun W : Fin K × Cell n m → ℝ => W (i,a)))
    exact ev.comp (measurable_snd.prodMk (b.cell_m.eval.comp measurable_fst))
  have mD : MeasurableSet D := by
    have me : Measurable (fun z : Past × (Fin K × Cell n m → ℝ) => evaluateBatch b z.1 z.2 - b.score A z.1) :=
      (Finset.measurable_sum _ fun i _ => (b.weight_m.eval.comp measurable_fst).mul (mW i)).sub
        (Finset.measurable_sum _ fun i _ => (b.weight_m.eval.comp measurable_fst).mul (mA i))
    exact (measurable_fst mS).inter (measurableSet_lt measurable_const me.abs)
  have joint : (law E).map (fun ω => (atStage P ω H,freshWindow H K ω))=U.prod V := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (measurable_atStage P H).aemeasurable
      (measurable_freshWindow H K).aemeasurable).mp
    exact past_independent_window P E H (fun u : Fin K × Cell n m => H+u.1.val)
      Prod.snd (fun _ => Nat.le_add_right _ _)
  let r := ENNReal.ofReal (2*exp (-d^2/(2*v)))
  have sect (h : Past) : V (Prod.mk h ⁻¹' D) ≤ S.indicator (fun _ => r) h := by
    classical
    rw [show V (Prod.mk h ⁻¹' D) = law E ((freshWindow H K) ⁻¹' (Prod.mk h ⁻¹' D)) from
      Measure.map_apply (measurable_freshWindow H K) ((measurable_const.prodMk measurable_id) mD)]
    by_cases yes : h∈S
    · rw [indicator_of_mem yes]
      exact (measure_mono (fun ω z => z.2)).trans (fixed_batch_tail b E h H vp (bound h) dp)
    · rw [indicator_of_not_mem yes,show freshWindow H K ⁻¹' (Prod.mk h ⁻¹' D)=∅ from
        Set.eq_empty_of_forall_not_mem (fun _ z => yes z.1),measure_empty]
  change law E ((fun ω => (atStage P ω H,freshWindow H K ω)) ⁻¹' D) ≤ _
  rw [←Measure.map_apply ((measurable_atStage P H).prodMk (measurable_freshWindow H K)) mD,joint,Measure.prod_apply mD]
  apply (lintegral_mono sect).trans_eq
  rw [lintegral_indicator mS,lintegral_const,Measure.restrict_apply_univ,
    show U S =law E ((fun ω => atStage P ω H) ⁻¹' S) from Measure.map_apply (measurable_atStage P H) mS,mul_comm]

/-- A rule implementing this block on its declared raw stages inherits the
conditional tail bound for its own observable estimator. -/
theorem operational_batch_tail (P : Rule n m) (b : LinearBatch n m K) (E : CellLaws A c) (H : ℕ)
    (runs : ∀ i : Fin K, ∀ h, P.cell (H+i.val) h = b.cell (pastPrefix H h) i)
    {v : ℝ≥0} (vp : 0<v) (bound : ∀ h, ∑ i,sqNN (b.weight h i)*c ≤ v) {d : ℝ} (dp : 0<d)
    (S : Set Past) (mS : MeasurableSet S) :
    law E {ω | let h := atStage P ω H; h∈S ∧ d < |b.readout H (atStage P ω (H+K))-b.score A h|} ≤
      law E ((fun ω => atStage P ω H) ⁻¹' S)*ENNReal.ofReal (2*exp (-d^2/(2*v))) := by
  have eq ω : b.readout H (atStage P ω (H+K)) = evaluateBatch b (atStage P ω H) (freshWindow H K ω) := by
    unfold LinearBatch.readout evaluateBatch freshWindow
    rw [stage_prefix P ω (Nat.le_add_right H K)]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    change (atStage P ω (H+K)).2 (H+i.val) = _
    rw [show (atStage P ω (H+K)).2 (H+i.val) = ω (some (H+i.val,P.cell (H+i.val) (atStage P ω (H+i.val)))) from
      history_recorded P ω (Nat.add_lt_add_left i.isLt H),runs,stage_prefix P ω (Nat.le_add_right H i.val)]
  simp_rw [eq]
  exact conditional_batch_tail P b E H vp bound dp S mS

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

