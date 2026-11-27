import MatrixGames.OptimalSimplexWeightShape
import MatrixGames.GaussianAuxiliaryDirections

/-! Quadratic transportation of the empirical simplex weights of all exact optimizers. -/
namespace GameUniqueness.SimplexTransport
open MeasureTheory ProbabilityTheory Filter Real Set ActualDeletion ActualSupport Residual
open scoped BigOperators Topology

noncomputable def target (z : ℝ) := sqrt (2*π)*max z 0

def close {N : ℕ} (w : Fin N → ℝ) (ε : ℝ) : Prop :=
  ∃ P : ProbabilityMeasure (Fin N × ℝ),
    (∀ j : Fin N, ((P : Measure (Fin N × ℝ)).map Prod.fst).real {j} = (N:ℝ)⁻¹) ∧
    (P : Measure (Fin N × ℝ)).map Prod.snd=gaussianReal 0 1 ∧
    (∫ t : Fin N × ℝ, ((N:ℝ)*w t.1-target t.2)^2 ∂(P : Measure (Fin N × ℝ))) ≤ ε^2

private theorem target_meas : Measurable target := by unfold target; fun_prop

private theorem target_second : Integrable (fun z => (target z)^2) (gaussianReal 0 1) ∧
    (∫ z, (target z)^2 ∂gaussianReal 0 1) = π := by
  let g := fun z : ℝ => (max (-z) 0)^2
  have gm : Measurable g := by dsimp [g]; fun_prop
  have hi : Integrable (g ∘ Neg.neg) (gaussianReal 0 1) :=
    (GaussianBridge.gaussian_neg.integrable_comp gm.aestronglyMeasurable).2 GaussianBridge.negative_square.1
  have hmean : (∫ z, g (-z) ∂gaussianReal 0 1)=1/2 := by
    rw [←integral_map measurable_neg.aemeasurable gm.aestronglyMeasurable,
      GaussianBridge.gaussian_neg.map_eq]
    exact GaussianBridge.negative_square.2
  have eqn (z : ℝ) : (target z)^2=(2*π)*g (-z) := by
    simp only [target,g,neg_neg,mul_pow,sq_sqrt (by positivity : 0≤2*π)]
  simp_rw [eqn]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hmean]
  ring

private noncomputable def tail (r : ℕ) := {z : ℝ | (r:ℝ)<target z}.indicator (fun z => (target z)^2)

private theorem tail_int (r : ℕ) : Integrable (tail r) (gaussianReal 0 1) :=
  target_second.1.indicator (measurableSet_lt measurable_const target_meas)

private theorem tail_small (δ : ℝ) (hδ : 0<δ) : ∃ r, (∫ z, tail r z ∂gaussianReal 0 1)<δ := by
  have h := tendsto_integral_of_dominated_convergence (μ:=gaussianReal 0 1)
    (f:=fun _ : ℝ => (0:ℝ)) (fun z => (target z)^2)
    (fun r => (tail_int r).aestronglyMeasurable) target_second.1
    (fun r => ae_of_all _ fun z => by
      by_cases h : (r:ℝ)<target z <;> simp [tail,h,Real.norm_eq_abs,abs_sq,sq_nonneg])
    (ae_of_all _ fun z => by
      obtain ⟨r,hr⟩ := exists_nat_gt (target z)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop r] with k hk
      have hl : ¬(k:ℝ)<target z := not_lt.mpr (hr.le.trans (Nat.cast_le.mpr hk))
      simp [tail,hl])
  exact (h.eventually_lt_const (by simpa using hδ)).exists

private theorem raise_order {N : ℕ} (hn : 0<N) (w : Fin N → ℝ) (nn : ∀ j, 0≤w j)
    (η ε : ℝ) (r : ℕ) (budget : (1+2*(r:ℝ))*η+2*(∫ z, tail r z ∂gaussianReal 0 1)≤ε^2)
    (hw : SimplexShape.close w η) (energy_bound : |(N:ℝ)*energy w-π|<η) : close w ε := by
  obtain ⟨P,idx,gauss,cost⟩ := hw
  let μ : Measure (Fin N × ℝ) := P
  let x := fun (i : Fin N) => (N:ℝ)*w i
  let X := fun t : Fin N × ℝ => x t.1
  let Y := fun t : Fin N × ℝ => target t.2
  have px : MeasurePreserving Prod.fst μ (μ.map Prod.fst) := ⟨measurable_fst,rfl⟩
  have py : MeasurePreserving Prod.snd μ (gaussianReal 0 1) := ⟨measurable_snd,gauss⟩
  have lx₀ : MemLp x 2 (μ.map Prod.fst) :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2 Integrable.of_finite
  have lx : MemLp X 2 μ := lx₀.comp_measurePreserving px
  have ly : MemLp Y 2 μ := ((memLp_two_iff_integrable_sq target_meas.aestronglyMeasurable).2
    target_second.1).comp_measurePreserving py
  have ix := lx.integrable_sq
  have iy := ly.integrable_sq
  have idif : Integrable (fun t => |X t-Y t|) μ := ((lx.sub ly).integrable (by norm_num)).abs
  have it : Integrable (fun t : Fin N × ℝ => tail r t.2) μ :=
    (py.integrable_comp (tail_int r).aestronglyMeasurable).2 (tail_int r)
  have ex : (∫ t, (X t)^2 ∂μ)=(N:ℝ)*energy w := by
    change (∫ t : Fin N × ℝ, (x t.1)^2 ∂μ)=_
    rw [← integral_map (f:=fun i => (x i)^2) measurable_fst.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable,integral_fintype _ Integrable.of_finite]
    have h (j : Fin N) : (N:ℝ)⁻¹ * (x j)^2 = N*(w j)^2 := by dsimp [x]; field_simp; ring
    simp only [μ,idx,smul_eq_mul,h,←Finset.mul_sum,energy]
  have ey : (∫ t, (Y t)^2 ∂μ)=π := by
    change (∫ t : Fin N × ℝ, (target t.2)^2 ∂μ)=_
    rw [←integral_map (f:=fun z => (target z)^2) measurable_snd.aemeasurable
      (target_meas.pow_const _).aestronglyMeasurable,py.map_eq,target_second.2]
  have et : (∫ t : Fin N × ℝ, tail r t.2 ∂μ) = ∫ z, tail r z ∂gaussianReal 0 1 := by
    rw [←py.map_eq,integral_map py.measurable.aemeasurable]
    rw [py.map_eq]
    exact (tail_int r).aestronglyMeasurable
  have point (t) : (X t-Y t)^2 ≤ (X t)^2-(Y t)^2+2*(r:ℝ)*|X t-Y t|+2*tail r t.2 := by
    have hx : 0≤X t := mul_nonneg (Nat.cast_nonneg _) (nn _)
    have hy : 0≤Y t := mul_nonneg (sqrt_nonneg _) (le_max_right _ _)
    by_cases h : (r:ℝ)<target t.2
    · rw [show tail r t.2=(target t.2)^2 by simp [tail,h]]
      change _ ≤ _+2*(Y t)^2
      nlinarith only [mul_nonneg hx hy,mul_nonneg (Nat.cast_nonneg r) (abs_nonneg (X t-Y t))]
    · have hl : Y t≤r := le_of_not_gt h
      have hh := mul_le_mul (show Y t-X t ≤ |X t-Y t| by simpa [abs_sub_comm] using le_abs_self (Y t-X t))
        hl hy (abs_nonneg _)
      simp [tail,h]
      nlinarith only [hh]
  have hbound := integral_mono (lx.sub ly).integrable_sq
    (((ix.sub iy).add (idif.const_mul (2*(r:ℝ)))).add (it.const_mul 2)) point
  rw [integral_add' ((ix.sub iy).add (idif.const_mul (2*(r:ℝ)))) (it.const_mul 2),
    integral_add' (ix.sub iy) (idif.const_mul (2*(r:ℝ))),integral_sub' ix iy,ex,ey,
    integral_const_mul,integral_const_mul,et] at hbound
  have c : (∫ t, |X t-Y t| ∂μ)≤η := cost
  have hcost := mul_le_mul_of_nonneg_left c (by positivity : 0≤2*(r:ℝ))
  refine ⟨P,idx,gauss,hbound.trans ?_⟩
  linarith only [budget,hcost,(abs_lt.mp energy_bound).2]

/-- Above every fixed W₂ tolerance, the probability that either optimal face
contains a violating simplex vector is exponentially small. -/
theorem all (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) (ε : ℝ) (he : 0<ε) :
    ∃ C>0, ∃ c>0, ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real
      {z | ∃ w, (RowOptimalAt (readBoard z) (Selector.v (readBoard z)) w ∨
        ColOptimalAt (readBoard z) (Selector.v (readBoard z)) w) ∧ ¬close w ε} ≤ C*exp (-c*(n+1)) := by
  obtain ⟨r,small⟩ := tail_small (ε^2/4) (by positivity)
  let η := ε^2/(2*(1+2*(r:ℝ)))
  have hη : 0<η := by dsimp [η]; positivity
  have budget : (1+2*(r:ℝ))*η+2*(∫ z, tail r z ∂gaussianReal 0 1)≤ε^2 := by
    have h : (1+2*(r:ℝ))*η = ε^2/2 := by dsimp [η]; field_simp; ring
    rw [h]; linarith
  obtain ⟨C,hC,c,hc,H⟩ := SimplexShape.all μ sym h₂ σ hσ var η hη
  refine ⟨C,hC,c,hc,?_⟩
  filter_upwards [H] with n H
  apply (measureReal_mono (μ:=law μ (n+1) (n+1)) ?_).trans H
  rintro z ⟨w,hw,bad⟩
  refine ⟨w,hw,fun h => bad (raise_order (Nat.succ_pos n) w ?_ η ε r budget h.1 h.2)⟩
  exact hw.elim (fun f => f.1.1) (fun f => f.1.1)

end GameUniqueness.SimplexTransport
