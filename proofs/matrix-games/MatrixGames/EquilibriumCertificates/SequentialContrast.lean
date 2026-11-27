import MatrixGames.EquilibriumCertificates.UniformSampling
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-! Repeated sampling for a named linear contrast. Each test reads successive
fresh blocks and accepts once its running average is sufficiently close to the
named value. The type-I error over all checking times and the expected number
of blocks at the named instance have explicit geometric bounds. -/

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal NNReal BigOperators

namespace GameUniqueness.EquilibriumCertificates.SequentialContrast

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def average (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (∑ u : Fin (t+1), X u ω)/(t+1 : ℕ)

def pass (X : ℕ → Ω → ℝ) (a d : ℝ) (t : ℕ) : Set Ω :=
  {ω | |average X t ω - a| ≤ d/3}

def ever (X : ℕ → Ω → ℝ) (a d : ℝ) : Set Ω := ⋃ t, pass X a d t

/-- Block number j+1 is read whenever the first j tests have all failed. -/
def stillReading (X : ℕ → Ω → ℝ) (a d : ℝ) (j : ℕ) : Set Ω :=
  {ω | ∀ u : Fin j, ω ∉ pass X a d u}

noncomputable def blocks (X : ℕ → Ω → ℝ) (a d : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' j, (stillReading X a d j).indicator (fun _ => (1:ℝ≥0∞)) ω

omit [IsProbabilityMeasure μ] in
theorem expected_blocks (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (a d : ℝ) :
    (∫⁻ ω, blocks X a d ω ∂μ) = ∑' j, μ (stillReading X a d j) := by
  have hp (j : ℕ) : MeasurableSet (pass X a d j) := by
    unfold pass average
    exact measurableSet_le (by fun_prop) measurable_const
  have hj (j : ℕ) : MeasurableSet (stillReading X a d j) := by
    unfold stillReading
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun u => (hp u).compl
  unfold blocks
  rw [lintegral_tsum (fun j => (measurable_const.indicator (hj j)).aemeasurable)]
  simp [lintegral_indicator,hj]

/-- The exponential factor per additional block. -/
noncomputable def ratio (d : ℝ) (v : ℝ≥0) := exp (-(d/3)^2/(2*v))

private theorem average_tail (X : ℕ → Ω → ℝ) (b : ℝ) {d : ℝ} (hd : 0<d)
    {v : ℝ≥0} (hv : 0<v) (hi : iIndepFun (fun t ω => X t ω-b) μ)
    (hg : ∀ t, HasSubgaussianMGF (fun ω => X t ω-b) v μ) (j : ℕ) :
    μ {ω | d/3 < |average X j ω-b|} ≤ ENNReal.ofReal (2*(ratio d v)^(j+1)) := by
  have bnd := cell_average_tail (μ:=μ) (Nat.zero_lt_succ j)
    (fun u : Fin (j+1) => X u) b (show 0≤d/3 by linarith) hv
    (hi.precomp (g:=Fin.val) Fin.val_injective) (fun u => hg u)
  have idexp : -(↑(j+1:ℕ):ℝ)*(d/3)^2/(2*v) = (j+1:ℕ)* (-(d/3)^2/(2*v)) := by ring
  rw [idexp,Real.exp_nat_mul] at bnd
  simpa only [average,ratio,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal bnd

theorem geometric {r : ℝ} (hr : 0≤r) (hr1 : r<1) :
    (∑' t : ℕ, ENNReal.ofReal (2*r^(t+1))) = ENNReal.ofReal (2*r/(1-r)) := by
  have he : ∀ t : ℕ, 2*r^(t+1) = (2*r)*r^t := fun t => by rw [pow_succ]; ring
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one hr hr1).mul_left _), tsum_mul_left,tsum_geometric_of_lt_one hr hr1,div_eq_mul_inv]

omit [IsProbabilityMeasure μ] in
/-- A finite or infinite scan of the pass events has controlled error on
every false contrast, even when a global algorithm may stop testing early. -/
theorem false_acceptance_of_tails (X : ℕ → Ω → ℝ) {a b d : ℝ} (hd : 0<d)
    (falseAt : d ≤ |b-a|) {v : ℝ≥0} (hr : ratio d v < 1)
    (tail : ∀ j, μ {ω | d/3 < |average X j ω-b|} ≤ ENNReal.ofReal (2*(ratio d v)^(j+1))) :
    μ (ever X a d) ≤ ENNReal.ofReal (2*ratio d v/(1-ratio d v)) := by
  apply (measure_iUnion_le _).trans
  rw [← geometric (r:=ratio d v) (le_of_lt (exp_pos _)) hr]
  apply ENNReal.tsum_le_tsum
  intro j
  apply (measure_mono (t:={ω | d/3 < |average X j ω-b|}) ?_).trans (tail j)
  intro ω h
  change |average X j ω-a| ≤ d/3 at h
  change d/3 < |average X j ω-b|
  linarith [abs_sub_le b (average X j ω) a, abs_sub_comm b (average X j ω)]

/-- At the target mean the total expected number of blocks includes the first
unconditional block and a summable tail of retries. -/
theorem named_expected_of_tails (X : ℕ → Ω → ℝ) (hm : ∀ t, Measurable (X t)) {a d : ℝ}
    {v : ℝ≥0} (hr : ratio d v < 1)
    (tail : ∀ j, μ {ω | d/3 < |average X j ω-a|} ≤ ENNReal.ofReal (2*(ratio d v)^(j+1))) :
    (∫⁻ ω, blocks X a d ω ∂μ) ≤ 1+ENNReal.ofReal (2*ratio d v/(1-ratio d v)) := by
  have decomp : (∑' j, μ (stillReading X a d j)) =
      μ (stillReading X a d 0) + ∑' j : ℕ, μ (stillReading X a d (j+1)) :=
    tsum_eq_zero_add' (f:=fun j => μ (stillReading X a d j)) ENNReal.summable
  rw [expected_blocks (μ:=μ) X hm a d, decomp,
    ← geometric (r:=ratio d v) (le_of_lt (exp_pos _)) hr]
  refine add_le_add (prob_le_one : μ (stillReading X a d 0) ≤ 1) (ENNReal.tsum_le_tsum fun j => ?_)
  apply (measure_mono (t:={ω | d/3 < |average X j ω-a|}) ?_).trans (tail j)
  intro ω h
  exact lt_of_not_ge (show ¬ |average X j ω-a| ≤ d/3 from h ⟨j,Nat.lt_succ_self _⟩)

theorem false_acceptance (X : ℕ → Ω → ℝ) {a b d : ℝ} (hd : 0<d)
    (hf : d ≤ |b-a|) {v : ℝ≥0} (hv : 0<v)
    (hi : iIndepFun (fun t ω => X t ω-b) μ) (hg : ∀ t, HasSubgaussianMGF (fun ω => X t ω-b) v μ)
    (hr : ratio d v < 1) :
    μ (ever X a d) ≤ ENNReal.ofReal (2*ratio d v/(1-ratio d v)) :=
  false_acceptance_of_tails X hd hf hr (average_tail X b hd hv hi hg)

theorem named_expected (X : ℕ → Ω → ℝ) (hm : ∀ t, Measurable (X t)) {a d : ℝ} (hd : 0<d)
    {v : ℝ≥0} (hv : 0<v) (hi : iIndepFun (fun t ω => X t ω-a) μ)
    (hg : ∀ t, HasSubgaussianMGF (fun ω => X t ω-a) v μ) (hr : ratio d v < 1) :
    (∫⁻ ω, blocks X a d ω ∂μ) ≤ 1+ENNReal.ofReal (2*ratio d v/(1-ratio d v)) :=
  named_expected_of_tails X hm hr (average_tail X a hd hv hi hg)

end GameUniqueness.EquilibriumCertificates.SequentialContrast
