import MatrixGames.EquilibriumCertificates.FiniteConditionalMeans
import MatrixGames.EquilibriumCertificates.RationalNoiseWeights

/-! # Coupling a real law to a finite list with prescribed column masses

Each conditional input law occupies one row of a finite transport table.
An entry sends that part of the row to the output atom of its column.
The row and column sums give the two marginals, including zero masses.
-/

namespace GameUniqueness.EquilibriumCertificates.DiscreteNoiseTransport
open MeasureTheory ConditionalAtoms Set Finset
open scoped BigOperators NNReal ENNReal
noncomputable section
variable {I O : Type*} [Fintype I] [Fintype O]

def coupling (r : I→O→ℝ≥0) (ν : I→Measure ℝ) (v : O→ℝ) : Measure (ℝ×ℝ) :=
  ∑ i, mix (r i) (fun j => (ν i).map (fun x => (x,v j)))

theorem marginals (r : I→O→ℝ≥0) (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (v : O→ℝ) :
    (coupling r ν v).map Prod.fst=mix (fun i => ∑ j,r i j) ν ∧
    (coupling r ν v).map Prod.snd=mix (fun j => ∑ i,r i j) (fun j => Measure.dirac (v j)) := by
  have m (j : O) : Measurable (fun x : ℝ => (x,v j)) := measurable_id.prodMk measurable_const
  constructor
  · ext S ms
    rw [Measure.map_apply measurable_fst ms]
    simp only [coupling,mix,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,
      ENNReal.coe_finset_sum,sum_mul,Measure.map_apply (m _) (measurable_fst ms)]
    rfl
  · ext S ms
    rw [Measure.map_apply measurable_snd ms]
    simp only [coupling,mix,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,
      ENNReal.coe_finset_sum,sum_mul,Measure.map_apply (m _) (measurable_snd ms)]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    by_cases a : v j∈S <;> simp [Set.preimage,Measure.dirac_apply' _ ms,a]

theorem cost (r : I→O→ℝ≥0) (ν : I→Measure ℝ) (v : O→ℝ)
    (hi : ∀ i j,Integrable (fun x : ℝ => |x-v j|) (ν i)) :
    (∫ z : ℝ×ℝ,|z.1-z.2| ∂coupling r ν v)=∑ i,∑ j,(r i j:ℝ)*∫ x,|x-v j| ∂ν i := by
  let f := fun z : ℝ×ℝ => |z.1-z.2|
  have mf : Measurable f := (measurable_fst.sub measurable_snd).abs
  have ma (j : O) : Measurable (fun x : ℝ => (x,v j)) := measurable_id.prodMk measurable_const
  have finite (i j) : Integrable f ((ν i).map (fun x => (x,v j))) :=
    (integrable_map_measure mf.aestronglyMeasurable (ma j).aemeasurable).mpr (hi i j)
  change (∫ z,f z ∂∑ i,mix (r i) (fun j => (ν i).map (fun x => (x,v j))))=_
  rw [integral_finset_sum_measure]
  · apply sum_congr rfl
    intro i _
    rw [mix_integral _ _ (finite i)]
    apply sum_congr rfl
    intro j _
    rw [integral_map (ma j).aemeasurable mf.aestronglyMeasurable]
  · exact fun i _ => mix_integrable _ _ (finite i)

theorem transport_bound (r : I→O→ℝ≥0) (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (v : O→ℝ) (Y : ℝ→ℝ) (x : I→ℝ) (ii : ∀ i,Integrable id (ν i)) (yi : ∀ i,Integrable Y (ν i)) :
    (∫ z : ℝ×ℝ,|z.1-z.2| ∂coupling r ν v) ≤
      (∑ i,((∑ j,r i j):ℝ≥0) * (∫ w,|w-Y w| ∂ν i)) +
      (∑ i,((∑ j,r i j):ℝ≥0) * (∫ w,|Y w-x i| ∂ν i)) +
      ∑ i,∑ j,(r i j:ℝ)*|x i-v j| := by
  rw [cost r ν v (fun i j => ((ii i).sub (integrable_const (v j))).abs)]
  push_cast
  simp only [sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [←mul_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (r i j).coe_nonneg
  have h : (∫ w,|w-v j| ∂ν i) ≤ ∫ w,(|w-Y w|+|Y w-x i|)+|x i-v j| ∂ν i := by
    apply integral_mono (((ii i).sub (integrable_const _)).abs)
      ((((ii i).sub (yi i)).abs.add ((yi i).sub (integrable_const _)).abs).add (integrable_const _))
    intro w
    have a := abs_add_le (w-Y w) (Y w-x i)
    have b := abs_add_le (w-x i) (x i-v j)
    rw [sub_add_sub_cancel] at a b
    change |w-v j| ≤ |w-Y w|+|Y w-x i|+|x i-v j|
    linarith
  have a : Integrable (fun w => |w-Y w|) (ν i) := ((ii i).sub (yi i)).abs
  have b : Integrable (fun w => |Y w-x i|) (ν i) := ((yi i).sub (integrable_const _)).abs
  have c : Integrable (fun w => |w-Y w|+|Y w-x i|) (ν i) := a.add b
  rw [integral_add c (integrable_const (|x i-v j|)),integral_add a b,integral_const] at h
  simpa using h

end
end GameUniqueness.EquilibriumCertificates.DiscreteNoiseTransport
