import MatrixGames.EquilibriumCertificates.AdaptiveObservationLaw
import MatrixGames.EquilibriumCertificates.WeightedBlockContrast

/-! A contrast test may begin after an earlier adaptive procedure, or may never
be reached. Finite or infinite retries after its start use fresh raw cell
observations. Both error and work scale with the probability of reaching it. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace GameUniqueness.EquilibriumCertificates.RandomStartContrast

open AdaptiveExperiment SequentialContrast BlockContrast

variable {n m M : ℕ} {B : Fin n → Fin m → ℝ} {c : ℝ≥0}

structure Entry (policy : Rule n m) where
  gate : ℕ → Set Past
  measurable : ∀ o, MeasurableSet (gate o)
  disjoint : Pairwise (fun u v => Disjoint ((fun ω => atStage policy ω u) ⁻¹' gate u) ((fun ω => atStage policy ω v) ⁻¹' gate v))

def arrival {policy : Rule n m} (H : Entry policy) (o : ℕ) : Set (Tape n m) :=
  (fun ω => atStage policy ω o) ⁻¹' H.gate o

theorem measurable_arrival {policy : Rule n m} (H : Entry policy) (o : ℕ) :
    MeasurableSet (arrival H o) := (H.measurable o).preimage (measurable_atStage policy o)

noncomputable def reached {policy : Rule n m} (H : Entry policy) (E : CellLaws B c) : ℝ≥0∞ :=
  ∑' o, law E (arrival H o)

theorem reached_le_one {policy : Rule n m} (H : Entry policy) (E : CellLaws B c) :
    reached H E ≤ 1 := by
  have dis : Pairwise (fun i j => Disjoint (arrival H i) (arrival H j)) := H.disjoint
  rw [reached, ← measure_iUnion dis (measurable_arrival H)]
  exact prob_le_one

def atTime (P : Design n m M) (o : ℕ) : Design n m M := {P with offset := o}

private theorem past_independent_average (policy : Rule n m) (P : Design n m M)
    (E : CellLaws B c) (o j : ℕ) :
    IndepFun (fun ω => atStage policy ω o) (average (read (atTime P o)) j) (law E) := by
  let s := fun z : Fin (j+1) × Fin M => o+(z.2.val+z.1.val*M)
  let a := fun z : Fin (j+1) × Fin M => P.cell z.2
  let g := fun x : (Fin (j+1) × Fin M → ℝ) =>
    (∑ u : Fin (j+1), ∑ v : Fin M, P.weight v * x (u,v))/(j+1 : ℕ)
  have h := past_independent_window policy E o s a (fun _ => Nat.le_add_right _ _)
  exact h.comp measurable_id (show Measurable g by unfold g; fun_prop)

private theorem arrival_tail {policy : Rule n m} (H : Entry policy) (P : Design n m M)
    (E : CellLaws B c) {d : ℝ} (hd : 0<d) (hv : 0<proxy P c) (o j : ℕ) :
    law E (arrival H o ∩ {ω | d/3 < |average (read (atTime P o)) j ω-target P B|}) ≤
      law E (arrival H o) * ENNReal.ofReal (2*ratio d (proxy P c)^(j+1)) := by
  let Q := {y : ℝ | d/3 < |y-target P B|}
  have hm : MeasurableSet Q := measurableSet_lt measurable_const (by fun_prop)
  have eq := (past_independent_average policy P E o j).measure_inter_preimage_eq_mul
    (H.gate o) Q (H.measurable o) hm
  exact eq.le.trans (mul_le_mul_left' (weighted_tail (atTime P o) E hd hv j) _)

def accepted {policy : Rule n m} (H : Entry policy) (P : Design n m M) (a d : ℝ) :
    Set (Tape n m) := ⋃ j, ⋃ o, arrival H o ∩ pass (read (atTime P o)) a d j

def reading {policy : Rule n m} (H : Entry policy) (P : Design n m M) (a d : ℝ) (j : ℕ) :
    Set (Tape n m) := ⋃ o, arrival H o ∩ stillReading (read (atTime P o)) a d j

noncomputable def blockCount {policy : Rule n m} (H : Entry policy) (P : Design n m M)
    (a d : ℝ) (ω : Tape n m) : ℝ≥0∞ :=
  ∑' j, (reading H P a d j).indicator (fun _ => (1:ℝ≥0∞)) ω

private theorem meas_reading {policy : Rule n m} (H : Entry policy) (P : Design n m M) (a d : ℝ) (j : ℕ) :
    MeasurableSet (reading H P a d j) := by
  apply MeasurableSet.iUnion
  intro o
  apply (measurable_arrival H o).inter
  unfold stillReading
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro u
  apply MeasurableSet.compl
  unfold pass SequentialContrast.average BlockContrast.read
  exact measurableSet_le (by fun_prop) measurable_const

theorem false_acceptance {policy : Rule n m} (H : Entry policy) (P : Design n m M)
    (E : CellLaws B c) {a d : ℝ} (hd : 0<d) (hf : d≤|target P B-a|)
    (hv : 0<proxy P c) (hr : ratio d (proxy P c)<1) :
    law E (accepted H P a d) ≤
      reached H E * ENNReal.ofReal (2*ratio d (proxy P c)/(1-ratio d (proxy P c))) := by
  let r := ratio d (proxy P c)
  rw [← SequentialContrast.geometric (r:=r) (le_of_lt (exp_pos _)) hr,← ENNReal.tsum_mul_left]
  apply (measure_iUnion_le _).trans
  apply ENNReal.tsum_le_tsum
  intro j
  rw [reached,← ENNReal.tsum_mul_right]
  apply (measure_iUnion_le _).trans
  apply ENNReal.tsum_le_tsum
  intro o
  apply (measure_mono (t:=arrival H o ∩
    {ω | d/3 < |average (read (atTime P o)) j ω-target P B|}) ?_).trans (arrival_tail H P E hd hv o j)
  rintro ω ⟨ha,hp⟩
  refine ⟨ha,?_⟩
  change |average (read (atTime P o)) j ω-a| ≤ d/3 at hp
  change d/3 < |average (read (atTime P o)) j ω-target P B|
  linarith [abs_sub_le (target P B) (average (read (atTime P o)) j ω) a,
    abs_sub_comm (target P B) (average (read (atTime P o)) j ω)]

theorem named_expected {policy : Rule n m} (H : Entry policy) (P : Design n m M)
    (E : CellLaws B c) {d : ℝ} (hd : 0<d) (hv : 0<proxy P c) (hr : ratio d (proxy P c)<1) :
    (∫⁻ ω, blockCount H P (target P B) d ω ∂law E) ≤
      reached H E * (1+ENNReal.ofReal (2*ratio d (proxy P c)/(1-ratio d (proxy P c)))) := by
  let r := ratio d (proxy P c)
  let f := fun j => law E (reading H P (target P B) d j)
  have h0 : f 0 ≤ reached H E := by
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun o => ?_)
    exact measure_mono inter_subset_left
  have hs (j : ℕ) : f (j+1) ≤ reached H E * ENNReal.ofReal (2*r^(j+1)) := by
    rw [reached,← ENNReal.tsum_mul_right]
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun o => ?_)
    apply (measure_mono (t:=arrival H o ∩
      {ω | d/3 < |average (read (atTime P o)) j ω-target P B|}) ?_).trans (arrival_tail H P E hd hv o j)
    rintro ω ⟨ha,hp⟩
    refine ⟨ha,?_⟩
    change d/3 < |SequentialContrast.average (BlockContrast.read (atTime P o)) j ω-target P B|
    exact lt_of_not_ge (hp ⟨j,Nat.lt_succ_self _⟩)
  unfold blockCount
  rw [lintegral_tsum (fun j => (measurable_const.indicator (meas_reading H P _ _ j)).aemeasurable)]
  simp only [lintegral_indicator,meas_reading,lintegral_const,Measure.restrict_apply_univ,one_mul]
  change (∑' j, f j) ≤ _
  rw [tsum_eq_zero_add' (f:=f) ENNReal.summable,mul_add,mul_one,
    ← SequentialContrast.geometric (r:=r) (le_of_lt (exp_pos _)) hr,← ENNReal.tsum_mul_left]
  exact add_le_add h0 (ENNReal.tsum_le_tsum hs)

/-- A finite menu of constant-block tests. Each test has its own length,
start gate, center and tolerance. -/
structure Test (n m : ℕ) where
  length : ℕ
  positive : 0 < length
  design : Design n m length
  center : ℝ
  tolerance : ℝ
  tolerance_pos : 0 < tolerance

noncomputable def testError (T : Test n m) (c : ℝ≥0) : ℝ≥0∞ :=
  let r := ratio T.tolerance (proxy T.design c)
  ENNReal.ofReal (2*r/(1-r))

def allAccepted {ι : Type*} {policy : Rule n m} (H : ι → Entry policy) (T : ι → Test n m) :
    Set (Tape n m) := ⋂ i, accepted (H i) (T i).design (T i).center (T i).tolerance

theorem family_error {ι : Type*} {policy : Rule n m} (H : ι → Entry policy)
    (T : ι → Test n m) (E : CellLaws B c) (i : ι)
    (bad : (T i).tolerance ≤ |target (T i).design B-(T i).center|)
    (hv : 0<proxy (T i).design c) (hr : ratio (T i).tolerance (proxy (T i).design c)<1) :
    law E (allAccepted H T) ≤ reached (H i) E * testError (T i) c :=
  (measure_mono (iInter_subset _ i)).trans
    (false_acceptance (H i) (T i).design E (T i).tolerance_pos bad hv hr)

theorem measurable_blockCount {policy : Rule n m} (H : Entry policy)
    (P : Design n m M) (a d : ℝ) : Measurable (blockCount H P a d) := by
  unfold blockCount
  exact Measurable.ennreal_tsum fun j => measurable_const.indicator (meas_reading H P a d j)

noncomputable def familyWork {ι : Type*} [Fintype ι] {policy : Rule n m}
    (H : ι → Entry policy) (T : ι → Test n m) (ω : Tape n m) : ℝ≥0∞ :=
  ∑ i, ((T i).length:ℝ≥0∞) * blockCount (H i) (T i).design (T i).center (T i).tolerance ω

theorem expected_family_work {ι : Type*} [Fintype ι] {policy : Rule n m}
    (H : ι → Entry policy) (T : ι → Test n m) (E : CellLaws B c)
    (names : ∀ i, (T i).center = target (T i).design B)
    (hv : ∀ i, 0<proxy (T i).design c)
    (hr : ∀ i, ratio (T i).tolerance (proxy (T i).design c)<1) :
    (∫⁻ ω, familyWork H T ω ∂law E) ≤
      ∑ i, (T i).length * (reached (H i) E * (1+testError (T i) c)) := by
  unfold familyWork
  rw [lintegral_finset_sum _ (fun i _ => measurable_const.mul (measurable_blockCount _ _ _ _))]
  apply Finset.sum_le_sum
  intro i _
  rw [lintegral_const_mul _ (measurable_blockCount _ _ _ _), names i]
  exact mul_le_mul_left' (named_expected (H i) (T i).design E (T i).tolerance_pos (hv i) (hr i)) _

end GameUniqueness.EquilibriumCertificates.RandomStartContrast
