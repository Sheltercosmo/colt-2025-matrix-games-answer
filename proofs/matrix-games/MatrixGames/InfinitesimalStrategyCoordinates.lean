import MatrixGames.HalfNormalCosineTransform
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Recovery of infinitesimal coordinates from the unit-energy normalization
and a first-moment coupling with the positive part of a standard Gaussian. -/
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators Topology
namespace GameUniqueness.DirectionCoupling

private theorem coordinate_sq_bound {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (hu : ∑ j, (v j)^2 = 1) (P : Measure (Fin n × ℝ)) [IsProbabilityMeasure P]
    (idx : ∀ j, (P.map Prod.fst).real {j} = (n:ℝ)⁻¹)
    (gauss : P.map Prod.snd = gaussianReal 0 1) (t : ℝ) (ht : 0 < t) (j : Fin n) :
    (v j)^2 ≤ 1-dslope Real.exp 0 (-(t^2)) +
      (2*t*(∫ w, |sqrt n*v w.1-sqrt 2*max w.2 0| ∂P) + 4/(n:ℝ))/t^2 := by
  let b := fun j => sqrt n*v j
  let c := ∫ w, |sqrt n*v w.1-sqrt 2*max w.2 0| ∂P
  let a := fun i => (t*b i)^2 - 2*(1-cos (t*b i))
  have ha (i) : 0 ≤ a i := by
    have h := one_sub_sq_div_two_le_cos (x := t*b i)
    dsimp [a]
    linarith
  have hs := Finset.single_le_sum (s := Finset.univ) (f := a) (fun i _ => ha i) (Finset.mem_univ j)
  have he (i) : (t*b i)^2 = (n:ℝ)*t^2*(v i)^2 := by
    simp [b,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hsum : (∑ i, a i) = (n:ℝ)*t^2 - 2*n + 2*∑ i, cos (t*b i) := by
    simp only [a,he,Finset.sum_sub_distrib,←Finset.mul_sum,hu,mul_one,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hsum] at hs
  have hc := HalfNormal.empirical_cos_coupling b P idx gauss t
  rw [abs_of_pos ht] at hc
  have hmean := (abs_le.mp hc).2
  change (∑ i, cos (t*b i))/(n:ℝ) - (1+Real.exp (-(t^2)))/2 ≤ t*c at hmean
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsum' := (div_le_iff₀ hn').mp (sub_le_iff_le_add.mp hmean)
  have hd := sub_smul_dslope Real.exp 0 (-(t^2))
  simp only [sub_zero,smul_eq_mul,exp_zero] at hd
  have hcos := neg_one_le_cos (t*b j)
  dsimp only [a] at hs
  rw [he] at hs
  change (v j)^2 ≤ 1-dslope Real.exp 0 (-(t^2)) + (2*t*c+4/(n:ℝ))/t^2
  field_simp [ht.ne',hn'.ne']
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [hs,hsum',hcos,congrArg (fun x : ℝ => (n:ℝ)*x) hd]

/-- A W₁ coupling with the normalized half-Gaussian, plus the exact
finite-dimensional unit-energy identity, prevents a macroscopic coordinate.
No separate uniform-integrability estimate is required. -/
theorem infinitesimal_from_couplings (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hpos : ∀ n, 0 < N n) (v : (n : ℕ) → Fin (N n) → ℝ)
    (unit : ∀ n, ∑ j, (v n j)^2 = 1) (P : (n : ℕ) → Measure (Fin (N n) × ℝ))
    [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n:ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ w, |sqrt (N n)*v n w.1-sqrt 2*max w.2 0| ∂P n)
      atTop (𝓝 0)) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n j, |v n j| ≤ d n := by
  classical
  letI (n : ℕ) : Nonempty (Fin (N n)) := ⟨⟨0,hpos n⟩⟩
  let d := fun n => Finset.univ.sup' Finset.univ_nonempty (fun i => |v n i|)
  have hd (n) (i : Fin (N n)) : |v n i| ≤ d n := Finset.le_sup' (fun j : Fin (N n) => |v n j|) (Finset.mem_univ i)
  refine ⟨d,?_,hd⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd0 : Tendsto (fun t : ℝ => -(t^2)) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => -(t^2)) by fun_prop).continuousAt.tendsto (x := 0)
  have hds := (continuousAt_dslope_same.2 (differentiable_exp 0)).tendsto.comp hd0
  have hlim : Tendsto (fun t : ℝ => 1-dslope Real.exp 0 (-(t^2))) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub hds
  obtain ⟨δ,hδ,H⟩ := Metric.tendsto_nhds_nhds.mp hlim (ε^2/4) (by positivity)
  let t := δ/2
  have ht : 0 < t := by dsimp [t]; positivity
  have Ht : 1-dslope Real.exp 0 (-(t^2)) < ε^2/4 := by
    have h := H (show dist t 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; dsimp [t]; linarith)
    rw [Real.dist_eq,sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hN' := (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).comp hN
  have hE := ((cost.const_mul (2*t)).add hN').div_const (t^2)
  simp only [mul_zero,zero_add,zero_div] at hE
  filter_upwards [hE.eventually_lt_const (by positivity : 0 < ε^2/4)] with n hn
  have hn' (j : Fin (N n)) : |v n j| ≤ ε*3/4 := by
    have h := coordinate_sq_bound (hpos n) (v n) (unit n) (P n) (idx n) (gauss n) t ht j
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ ε*3/4)).mp
    rw [sq_abs]
    dsimp only [Function.comp_apply] at hn
    nlinarith only [h,hn,Ht,sq_nonneg ε]
  have hhi : d n ≤ ε*3/4 := Finset.sup'_le _ _ fun j _ => hn' j
  have hlo : 0 ≤ d n := (abs_nonneg _).trans (hd n ⟨0,hpos n⟩)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hlo]
  linarith

end GameUniqueness.DirectionCoupling
