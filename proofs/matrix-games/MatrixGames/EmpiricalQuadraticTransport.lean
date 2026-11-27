import MatrixGames.EmpiricalHistogramCouplings
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Empirical quadratic transport under only a second moment. The first
marginal retains the actual observation labels, even at repeated values. -/
namespace GameUniqueness.EmpiricalCoupling
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

abbrev uniform (n : ℕ) := (PMF.uniformOfFintype (Fin (n+1))).toMeasure

theorem uniform_point (n : ℕ) (i : Fin (n+1)) : (uniform n).real {i} = ((n+1:ℕ):ℝ)⁻¹ := by
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast]

theorem average (a : ℕ → ℝ) (n : ℕ) : (∫ i, a i.val ∂uniform n) =
    (∑ j ∈ Finset.range (n+1), a j)/(n+1:ℕ) := by
  rw [integral_fintype _ Integrable.of_finite,←Fin.sum_univ_eq_sum_range]
  simp only [uniform_point,smul_eq_mul,←Finset.mul_sum,div_eq_inv_mul]

private theorem sample_average (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure T) (X : ℕ → Ω → T) (hX : ∀ i, MeasurePreserving (X i) P μ)
    (ind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (f : T → ℝ) (hm : Measurable f) (hi : Integrable f μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∫ i, f (X i.val ω) ∂uniform n) atTop (𝓝 (∫ t, f t ∂μ)) := by
  have hd (i) : IdentDistrib (f ∘ X i) (f ∘ X 0) P P :=
    (show IdentDistrib (X i) (X 0) P P from ⟨(hX i).measurable.aemeasurable,
      (hX 0).measurable.aemeasurable,(hX i).map_eq.trans (hX 0).map_eq.symm⟩).comp hm
  have hi' := ((hX 0).integrable_comp hi.aestronglyMeasurable).2 hi
  have h := strong_law_ae_real (fun i => f ∘ X i) hi'
    (fun i j hij => (ind hij).comp hm hm) hd
  have e : (∫ o, f (X 0 o) ∂P) = ∫ t, f t ∂μ := by
    rw [←integral_map (hX 0).measurable.aemeasurable hm.aestronglyMeasurable,(hX 0).map_eq]
  filter_upwards [h] with ω hω
  have en (n : ℕ) : (∫ i, f (X i.val ω) ∂uniform n) = _ := average (fun i => f (X i ω)) n
  simp_rw [en]
  simpa only [Function.comp_apply,e] using hω.comp (tendsto_add_atTop_nat 1)

private theorem frequency {K : Type*} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure T) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → T) (hX : ∀ i, MeasurePreserving (X i) P μ)
    (ind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (g : T → K) (hg : Measurable g) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ k, ENNReal.ofReal c*
      uniform n ((fun i => g (X i.val ω)) ⁻¹' {k}) ≤ μ (g ⁻¹' {k}) := by
  classical
  have term (k : K) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ENNReal.ofReal c*
      uniform n ((fun i => g (X i.val ω)) ⁻¹' {k}) ≤ μ (g ⁻¹' {k}) := by
    let D := g ⁻¹' {k}
    have hm : MeasurableSet D := hg (measurableSet_singleton _)
    let a := D.indicator (fun _ => (1:ℝ))
    have ha : Measurable a := measurable_const.indicator hm
    have hi : Integrable a μ := (integrable_const _).indicator hm
    have h := sample_average P μ X hX ind a ha hi
    have er : ∫ z, a z ∂μ = μ.real D := by simp [a,integral_indicator_const _ hm]
    by_cases hp : μ D = 0
    · have no (i : ℕ) : ∀ᵐ ω ∂P, X i ω ∉ D := by
        apply ae_iff.mpr
        simp only [not_not]
        change P (X i ⁻¹' D) = 0
        rw [←Measure.map_apply (hX i).measurable hm,(hX i).map_eq,hp]
      filter_upwards [ae_all_iff.2 no] with ω hω
      apply Eventually.of_forall
      intro n
      have e : ((fun i : Fin (n+1) => g (X i.val ω)) ⁻¹' {k}) = ∅ :=
        Set.eq_empty_iff_forall_not_mem.mpr fun i => hω i.val
      simp [e]
    · have pp : 0 < μ.real D := ENNReal.toReal_pos hp (measure_ne_top _ _)
      filter_upwards [h] with ω hω
      rw [er] at hω
      have lim := hω.const_mul c
      filter_upwards [lim.eventually_lt_const (show c*μ.real D < μ.real D by nlinarith)] with n hn
      let S := ((fun i : Fin (n+1) => g (X i.val ω)) ⁻¹' {k})
      have eq : (∫ i, a (X i.val ω) ∂uniform n) = (uniform n).real S := by
        have ef : (fun i : Fin (n+1) => a (X i.val ω)) = S.indicator (fun _ => (1:ℝ)) := rfl
        rw [ef,integral_indicator_const _ (Set.Finite.measurableSet (Set.toFinite S))]
        simp
      rw [eq] at hn
      apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (measure_ne_top _ _)).mp
      simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le] using hn.le
  filter_upwards [ae_all_iff.2 term] with ω hω
  exact Filter.eventually_all.2 hω

private theorem approximate (μ : Measure T) (f : T → ℝ) (hf : MemLp f 2 μ)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : SimpleFunc T ℝ, Integrable (fun t => (f t-g t)^2) μ ∧ (∫ t, (f t-g t)^2 ∂μ) < η := by
  obtain ⟨g,hg,mg⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt (by norm_num)
    (ENNReal.ofReal_pos.mpr (sqrt_pos.2 hη)).ne'
  have m := hf.sub mg
  refine ⟨g,m.integrable_sq,?_⟩
  rw [m.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hg
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,Pi.sub_apply,
    ←one_div,←Real.sqrt_eq_rpow] at hg
  have h := (ENNReal.ofReal_lt_ofReal_iff (sqrt_pos.2 hη)).mp hg
  exact (sqrt_lt_sqrt_iff_of_pos hη).mp h

/-- Almost surely, every sufficiently large empirical sample admits a
coupling of its exact uniform observation index with the original measure
whose transformed squared cost is below the given tolerance. -/
theorem sample_transport (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure T)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → T) (hX : ∀ i, MeasurePreserving (X i) P μ)
    (ind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (Y : T → ℝ) (my : Measurable Y) (hy : MemLp Y 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ Q : Measure (Fin (n+1) × T), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = uniform n ∧ Q.map Prod.snd = μ ∧
      (∫ z, (Y (X z.1.val ω)-Y z.2)^2 ∂Q) < ε := by
  classical
  obtain ⟨s,si,small⟩ := approximate μ Y hy (show 0 < ε/24 by positivity)
  let g := fun t : T => (⟨s t,s.mem_range_self t⟩ : ↥s.range)
  have gm : Measurable g := s.measurable.subtype_mk
  let M := ∑ k : ↥s.range, |k.val|
  have hb (k : ↥s.range) : |k.val| ≤ M := Finset.single_le_sum
    (f := fun k : ↥s.range => |k.val|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  let δ := min (1/2:ℝ) (ε/(48*(M^2+1)))
  have dpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have dsmall : δ ≤ 1/2 := min_le_left _ _
  have cpos : 0 < 1-δ := by linarith
  have clt : 1-δ < 1 := by linarith
  have de : 48*M^2*δ ≤ ε := by
    have e := (le_div_iff₀ (by positivity : 0 < 48*(M^2+1))).mp (min_le_right (1/2:ℝ) (ε/(48*(M^2+1))))
    change δ*(48*(M^2+1)) ≤ ε at e
    nlinarith
  have fr := frequency P μ X hX ind g gm cpos clt
  have fm : Measurable (fun t => (Y t-s t)^2) := (my.sub s.measurable).pow_const _
  have av := sample_average P μ X hX ind _ fm si
  filter_upwards [fr,av] with ω hf ha
  filter_upwards [hf,ha.eventually_lt_const (small.trans (by linarith : ε/24 < ε/12))] with n hn hsmall
  obtain ⟨Q,hQ,pf,pg,hcost⟩ := quantized_cost (uniform n) μ
    (fun i => g (X i.val ω)) g (measurable_of_finite _) gm (fun k => k.val)
    (fun i => Y (X i.val ω)) Y (measurable_of_finite _) my Integrable.of_finite si hb
    (ENNReal.ofReal_pos.mpr cpos) ((ENNReal.ofReal_lt_one).mpr clt) hn
  refine ⟨Q,hQ,pf,pg,hcost.trans_lt ?_⟩
  rw [ENNReal.toReal_ofReal cpos.le]
  change 3*((∫ i, (Y (X i.val ω)-s (X i.val ω))^2 ∂uniform n)+
    (∫ t, (Y t-s t)^2 ∂μ) + 4*M^2*(1-(1-δ))) < ε
  linarith

end
end GameUniqueness.EmpiricalCoupling
