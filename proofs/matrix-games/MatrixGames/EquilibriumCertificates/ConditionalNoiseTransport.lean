import MatrixGames.EquilibriumCertificates.DiscreteNoiseTransport
import MatrixGames.EquilibriumCertificates.FiniteNoisePartition

/-! # Transport estimates on a conditional partition

Summing the cost assigned to each row recovers the raw input error.
A uniform displacement of all output atoms increases the total cost by
at most that displacement, including when a row has probability zero.
-/
namespace GameUniqueness.EquilibriumCertificates.DiscreteNoiseTransport
open MeasureTheory Set Finset ConditionalAtoms FiniteNoisePartition
open scoped BigOperators NNReal ENNReal
noncomputable section
variable {I O : Type*} [Fintype I] [Fintype O]

theorem integrable_cost (r : I→O→ℝ≥0) (ν : I→Measure ℝ) (v : O→ℝ)
    (hi : ∀ i j, Integrable (fun x : ℝ => |x-v j|) (ν i)) :
    Integrable (fun z : ℝ×ℝ => |z.1-z.2|) (coupling r ν v) := by
  apply integrable_finset_sum_measure.mpr
  intro i _
  apply mix_integrable
  intro j
  exact (integrable_map_measure (measurable_fst.sub measurable_snd).abs.aestronglyMeasurable
    (measurable_id.prodMk measurable_const).aemeasurable).mpr (hi i j)

theorem displaced_output (r : I→O→ℝ≥0) (x : I→ℝ) (u v : O→ℝ)
    (full : (∑ i,∑ j,(r i j:ℝ))=1) {a : ℝ} (close : ∀ j,|v j-u j|≤a) :
    (∑ i,∑ j,(r i j:ℝ)*|x i-v j|)≤(∑ i,∑ j,(r i j:ℝ)*|x i-u j|)+a := by
  have b (i j) : |x i-v j|≤|x i-u j|+a := by
    have h := abs_add_le (x i-u j) (u j-v j)
    rw [sub_add_sub_cancel,abs_sub_comm (u j) (v j)] at h
    linarith [close j]
  calc
    _ ≤ ∑ i,∑ j,(r i j:ℝ)*(|x i-u j|+a) := sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (b i j) (r i j).coe_nonneg
    _ = _ := by simp only [mul_add,sum_add_distrib,←sum_mul,full,one_mul]

variable [MeasurableSpace I] [DiscreteMeasurableSpace I] {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem partition_cost {k : ℝ→I} (mk : Measurable k) (r : I→O→ℝ≥0)
    (rows : ∀ i,∑ j,r i j=weight μ k i) (Y : ℝ→ℝ) (x : I→ℝ) (v : O→ℝ)
    (ii : Integrable id μ) (my : Measurable Y) (iy : Integrable Y μ)
    {b : ℝ} (localError : ∀ i,weight μ k i≠0 → ∀ᵐ w ∂component μ k 0 i,|Y w-x i|≤b) :
    (∫ z : ℝ×ℝ,|z.1-z.2| ∂coupling r (component μ k 0) v) ≤
      (∫ w,|w-Y w| ∂μ)+b+∑ i,∑ j,(r i j:ℝ)*|x i-v j| := by
  let ν := component μ k 0
  letI (i : I) : IsProbabilityMeasure (ν i) := component_probability 0 i
  have ri (i : I) : Integrable id (ν i) := component_integrable 0 i ii measurable_id
  have yi (i : I) : Integrable Y (ν i) := component_integrable 0 i iy my
  have a := transport_bound r ν v Y x ri yi
  simp only [rows] at a
  have raw : (∑ i,(weight μ k i:ℝ)*∫ w,|w-Y w| ∂ν i) = ∫ w,|w-Y w| ∂μ := by
    rw [←mix_integral (f:=fun w : ℝ => |w-Y w|) (weight μ k) ν (fun i => ((ri i).sub (yi i)).abs),show mix (weight μ k) ν=μ from decompose mk 0]
  rw [raw] at a
  apply a.trans
  gcongr
  calc
    _ ≤ ∑ i,(weight μ k i:ℝ)*b := sum_le_sum fun i _ => by
      by_cases z : weight μ k i=0
      · simp [z]
      apply mul_le_mul_of_nonneg_left _ (weight μ k i).coe_nonneg
      have e := integral_mono_ae ((yi i).sub (integrable_const (x i))).abs (integrable_const b) (localError i z)
      simpa using e
    _ = _ := by rw [←sum_mul,←NNReal.coe_sum,full_weight mk]; simp

end
end GameUniqueness.EquilibriumCertificates.DiscreteNoiseTransport
