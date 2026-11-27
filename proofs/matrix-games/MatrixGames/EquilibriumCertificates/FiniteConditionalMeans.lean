import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-! # Replacing finite mixture components by their conditional means

The replacement preserves the mean and contracts the moment-generating
function at every real tilt. An explicit coupling records the transport
cost of the replacement. Mixture weights may vanish.
-/

namespace GameUniqueness.EquilibriumCertificates.ConditionalAtoms
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {I S : Type*} [Fintype I] [MeasurableSpace S]

def mix (w : I→ℝ≥0) (ν : I→Measure S) : Measure S := ∑ i,(w i : ℝ≥0∞) • ν i

theorem mix_probability {w : I→ℝ≥0} (total : ∑ i,w i=1) (ν : I→Measure S)
    [∀ i, IsProbabilityMeasure (ν i)] : IsProbabilityMeasure (mix w ν) := by
  constructor
  simp only [mix,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact_mod_cast total

theorem mix_integrable (w : I→ℝ≥0) (ν : I→Measure S) {f : S→ℝ} (hi : ∀ i,Integrable f (ν i)) :
    Integrable f (mix w ν) := by
  apply integrable_finset_sum_measure.mpr
  exact fun i _ => (hi i).smul_measure (by simp)

theorem mix_integral (w : I→ℝ≥0) (ν : I→Measure S) {f : S→ℝ} (hi : ∀ i,Integrable f (ν i)) :
    (∫ x,f x ∂mix w ν)=∑ i,(w i:ℝ)*(∫ x,f x ∂ν i) := by
  rw [mix,integral_finset_sum_measure]
  · simp [integral_smul_measure]
  · exact fun i _ => (hi i).smul_measure (by simp)

variable (w : I→ℝ≥0) (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]

def center (i : I) := ∫ x : ℝ,x ∂ν i
def atoms := mix w fun i => Measure.dirac (center ν i)
def coupling := mix w fun i => (ν i).map (fun x => (x,center ν i))

omit [∀ i,IsProbabilityMeasure (ν i)] in
private theorem atom_integral (f : ℝ→ℝ) :
    (∫ x,f x ∂atoms w ν)=∑ i,(w i:ℝ)*f (center ν i) := by
  rw [atoms,mix_integral _ _ (fun _ => integrable_dirac)]
  simp only [integral_dirac]

omit [∀ i,IsProbabilityMeasure (ν i)] in
theorem same_mean (hi : ∀ i,Integrable id (ν i)) : (∫ x : ℝ,x ∂atoms w ν)=(∫ x : ℝ,x ∂mix w ν) := by
  rw [atom_integral w ν (fun x : ℝ => x),mix_integral (f:=fun x : ℝ => x) w ν hi]
  rfl

/-- No symmetry assumption is used in the contraction. -/
theorem proxy_preserved {c : ℝ≥0} (hi : ∀ i,Integrable id (ν i))
    (tilts : ∀ (i : I) (t : ℝ),Integrable (fun x : ℝ => exp (t*x)) (ν i))
    (sg : HasSubgaussianMGF id c (mix w ν)) : HasSubgaussianMGF id c (atoms w ν) := by
  refine ⟨fun _ => mix_integrable _ _ (fun i => integrable_dirac),fun t => ?_⟩
  have jensen i : exp (t*center ν i) ≤ ∫ x : ℝ,exp (t*x) ∂ν i := by
    have h := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) ((hi i).const_mul t) (tilts i t)
    change exp (∫ x : ℝ,t*x ∂ν i)≤∫ x : ℝ,exp (t*x) ∂ν i at h
    rwa [integral_const_mul] at h
  have full := sg.mgf_le t
  change (∫ x : ℝ,exp (t*x) ∂mix w ν)≤_ at full
  rw [mix_integral w ν (fun i => tilts i t)] at full
  change (∫ x : ℝ,exp (t*x) ∂atoms w ν)≤_
  rw [atom_integral w ν (fun x : ℝ => exp (t*x))]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (jensen i) (w i).coe_nonneg).trans full

/-- The explicitly coupled pair has the original and compressed marginals. -/
theorem coupling_marginals : (coupling w ν).map Prod.fst=mix w ν ∧ (coupling w ν).map Prod.snd=atoms w ν := by
  have pair (i : I) : Measurable (fun x : ℝ => (x,center ν i)) := measurable_id.prodMk measurable_const
  constructor
  · ext s ms
    simp [coupling,mix,Measure.map_apply measurable_fst ms,Measure.finset_sum_apply,
      Measure.map_apply (pair _) (measurable_fst ms),Measure.smul_apply]
    rfl
  · ext s ms
    simp only [coupling,atoms,mix,Measure.map_apply measurable_snd ms,Measure.finset_sum_apply,
      Measure.smul_apply,Measure.map_apply (pair _) (measurable_snd ms)]
    apply sum_congr rfl
    intro i _
    by_cases h : center ν i∈s <;> simp [Set.preimage,Measure.dirac_apply' _ ms,h]

omit [∀ i,IsProbabilityMeasure (ν i)] in
theorem transport_cost (hi : ∀ i, Integrable (fun x : ℝ => |x-center ν i|) (ν i)) :
    (∫ z : ℝ×ℝ,|z.1-z.2| ∂coupling w ν)=∑ i,(w i:ℝ)*∫ x : ℝ,|x-center ν i| ∂ν i := by
  let f (z : ℝ×ℝ) := |z.1-z.2|
  have mf : Measurable f := (measurable_fst.sub measurable_snd).abs
  have pair (i : I) : Measurable (fun x : ℝ => (x,center ν i)) := measurable_id.prodMk measurable_const
  rw [coupling,mix_integral]
  · apply sum_congr rfl
    intro i _
    rw [integral_map (pair i).aemeasurable (f:=f) mf.aestronglyMeasurable]
  · intro i
    exact (integrable_map_measure mf.aestronglyMeasurable (pair i).aemeasurable).mpr (hi i)

end
end GameUniqueness.EquilibriumCertificates.ConditionalAtoms
