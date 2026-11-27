import MatrixGames.GaussianAuxiliaryDirections
import MatrixGames.BoundedDifferences

/-! Heterogeneous auxiliary rows can contain one fresh Gaussian coordinate
and any number of retained, possibly non-Gaussian, coordinates. -/
namespace GameUniqueness.AuxiliaryRowEnergy
open MeasureTheory ProbabilityTheory Real Residual Set
open scoped BigOperators NNReal

variable {J : Type*} [Fintype J]
theorem coordinate (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (i : J) :
    MeasurePreserving (fun r : J → ℝ => r i) (Measure.pi ν) (ν i) := by
  classical
  refine ⟨measurable_pi_apply i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  change Measure.pi ν (Function.eval i ⁻¹' s) = ν i s
  rw [← Set.univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Function.update_of_ne hj]
  · simp

theorem independent_coordinates (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] :
    iIndepFun (fun (i : J) (r : J → ℝ) => r i) (Measure.pi ν) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (measurable_pi_apply j).aemeasurable)).2
  change Measure.map id (Measure.pi ν) = _
  rw [Measure.map_id]
  exact congrArg Measure.pi (funext fun j => (coordinate ν j).map_eq.symm)

theorem product_second (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (L : ∀ j, MemLp id 2 (ν j)) (cent : ∀ j, ∫ x : ℝ, x ∂ν j = 0)
    (unit : ∀ j, ∫ x : ℝ, x^2 ∂ν j = 1) (w : J → ℝ) :
    MemLp (fun r => dot r w) 2 (Measure.pi ν) ∧
    (∫ r, (dot r w)^2 ∂Measure.pi ν) = energy w := by
  classical
  let P := Measure.pi ν
  let X := fun (j : J) (r : J → ℝ) => w j * r j
  have mx (j : J) : MemLp (fun r : J → ℝ => r j) 2 P := (L j).comp_measurePreserving (coordinate ν j)
  have mX (j : J) : MemLp (X j) 2 P := (mx j).const_mul _
  have x₀ (j : J) : (∫ r : J → ℝ, r j ∂P) = 0 := by
    have h := integral_map (μ := P) (f := id (α := ℝ)) (measurable_pi_apply j).aemeasurable measurable_id.aestronglyMeasurable
    rw [(coordinate ν j).map_eq] at h
    exact h.symm.trans (cent j)
  have x₂ (j : J) : (∫ r : J → ℝ, (r j)^2 ∂P) = 1 := by
    have h := integral_map (μ := P) (f := fun x : ℝ => x^2) (measurable_pi_apply j).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
    rw [(coordinate ν j).map_eq] at h
    exact h.symm.trans (unit j)
  have xm (j : J) : (∫ r, X j r ∂P) = 0 := by simp only [X,integral_const_mul,x₀,mul_zero]
  have ind := independent_coordinates ν
  have H := IndepFun.variance_sum (s := Finset.univ) (X := X) (fun i _ => mX i)
    (fun i _ j _ hij => (ind.indepFun hij).comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id))
  have ms := memLp_finset_sum' Finset.univ (fun j _ => mX j)
  rw [variance_def' ms] at H
  have zero : (∫ r, (∑ j, X j) r ∂P) = 0 := by
    simp_rw [Finset.sum_apply]
    rw [integral_finset_sum _ (fun j _ => (mX j).integrable one_le_two)]
    simp [xm]
  simp only [zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero] at H
  simp only [X,variance_mul,variance_def' (mx _),x₀,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,sub_zero,Pi.pow_apply,x₂,mul_one] at H
  have eqn : (∑ j, X j) = (fun r => dot r w) := by ext r; simp [X,dot,mul_comm]
  exact ⟨eqn ▸ ms,by simpa [P,dot,energy,mul_comm] using H⟩

theorem linear_subgaussian (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    {b : ℝ≥0} (sg : ∀ j, HasSubgaussianMGF id b (ν j)) (w : J → ℝ) (hu : energy w=1) :
    HasSubgaussianMGF (fun r => dot r w) b (Measure.pi ν) := by
  classical
  let c : J → ℝ≥0 := fun i => ⟨(w i)^2*(b:ℝ), by positivity⟩
  let X := fun i (r : J → ℝ) => w i * r i
  have sc (i : J) : HasSubgaussianMGF (fun t : ℝ => w i*t) (c i) (ν i) := by
    constructor
    · intro t
      simpa [mul_assoc] using (sg i).integrable_exp_mul (t*w i)
    · intro t
      have h := (sg i).mgf_le (t*w i)
      unfold mgf at h ⊢
      simp only [id_eq,mul_assoc] at h
      apply h.trans_eq
      congr 1
      change (b:ℝ)*(t*w i)^2/2 = ((w i)^2*b)*t^2/2
      ring
  have sx (i : J) : HasSubgaussianMGF (X i) (c i) (Measure.pi ν) := by
    apply HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable
    rw [(coordinate ν i).map_eq]
    exact sc i
  have ind := (independent_coordinates ν).comp (fun i (t:ℝ) => w i*t) (fun _ => measurable_const.mul measurable_id)
  have H := HasSubgaussianMGF.sum_of_iIndepFun (X := X) (s := Finset.univ) ind (fun i _ => sx i)
  have tot : (∑ i, c i) = b := by
    apply NNReal.eq
    push_cast [c]
    rw [←Finset.sum_mul,show (∑ i, (w i)^2)=1 from hu,one_mul]
  rw [tot] at H
  simpa [X,dot,mul_comm] using H

theorem product_symmetric (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (sym : ∀ j, MeasurePreserving (fun t : ℝ => -t) (ν j) (ν j)) :
    MeasurePreserving (fun r : J → ℝ => fun j => -r j) (Measure.pi ν) (Measure.pi ν) :=
  measurePreserving_pi ν ν sym

end GameUniqueness.AuxiliaryRowEnergy
