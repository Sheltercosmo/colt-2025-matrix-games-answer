import MatrixGames.EquilibriumCertificates.EmpiricalReportRisk
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform, equal-weight approximation of an arbitrary Borel report lottery. -/
namespace GameUniqueness.EquilibriumCertificates.ReportLottery
open MeasureTheory Filter Set Real Finset
open scoped Topology ENNReal BigOperators
noncomputable section
variable {n m N : ℕ}

theorem rational_empirical_suffices (μ : Measure (Report n m)) [IsProbabilityMeasure μ]
    (x : Fin N → Report n m) {ε γ : ℝ} (he : 0<ε)
    (h : ∀ B : RationalBoard n m, |empirical (realBoard B) ε x - μ.real (errors (realBoard B) ε)|≤γ)
    (A : Fin n → Fin m → ℝ) : |empirical A ε x - μ.real (errors A ε)|≤γ := by
  classical
  obtain ⟨B,hB⟩ := rational_approximation A he
  have me := (ENNReal.tendsto_toReal (measure_ne_top μ (errors A ε))).comp
    (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop μ (fun k => measurable_errors (realBoard (B k)) ε) hB)
  have allmem : ∀ᶠ k in atTop, ∀ i : Fin N, x i∈errors (realBoard (B k)) ε ↔ x i∈errors A ε :=
    eventually_all.mpr fun i => hB (x i)
  have pe : Tendsto (fun k => empirical (realBoard (B k)) ε x) atTop (𝓝 (empirical A ε x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [allmem] with k hk
    unfold empirical
    congr 1; apply sum_congr rfl; intro i _
    simp only [bit,hk i]
  exact le_of_tendsto' (pe.sub me).abs (fun k => h (B k))

private def allBad (μ : Measure (Report n m)) (N : ℕ) (ε γ : ℝ) :=
  {x : Fin N → Report n m | ∃ A, γ < |empirical A ε x - μ.real (errors A ε)|}

private theorem bad_eq_rational (μ : Measure (Report n m)) [IsProbabilityMeasure μ]
    {ε γ : ℝ} (he : 0<ε) : allBad μ N ε γ =
    {x : Fin N → Report n m | ∃ B : RationalBoard n m,
        γ < |empirical (realBoard B) ε x - μ.real (errors (realBoard B) ε)|} := by
  ext x
  constructor
  · rintro ⟨A,h⟩
    by_contra! no
    exact (not_le_of_gt h) (rational_empirical_suffices μ x he
      (fun B => le_of_not_gt (fun hb => no ⟨B,hb⟩)) A)
  · exact fun ⟨B,h⟩ => ⟨realBoard B,h⟩

theorem measurable_uniform_error (μ : Measure (Report n m)) [IsProbabilityMeasure μ]
    {ε γ : ℝ} (he : 0<ε) : MeasurableSet
      {x : Fin N → Report n m | ∃ A, γ < |empirical A ε x - μ.real (errors A ε)|} := by
  change MeasurableSet (allBad μ N ε γ)
  rw [bad_eq_rational μ he, setOf_exists]
  exact MeasurableSet.iUnion fun B =>
    measurableSet_lt measurable_const ((empirical_measurable (realBoard B) ε).sub_const _).abs

/-- With the indicated dimension-only size, a fresh iid empirical lottery has
at most one half chance of exceeding the prescribed uniform error on any board. -/
theorem iid_uniform_error (μ : Measure (Report n m)) [IsProbabilityMeasure μ]
    {ε γ : ℝ} (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ) :
    (Measure.pi (fun _ : Fin N => μ))
      {x | ∃ A, γ < |empirical A ε x - μ.real (errors A ε)|} ≤ ENNReal.ofReal (1/2) := by
  obtain ⟨e,surj⟩ := exists_surjective_nat (RationalBoard n m)
  let R k := {x : Fin N → Report n m | ∃ i : Fin (k+1),
    γ < |empirical (realBoard (e i.val)) ε x - μ.real (errors (realBoard (e i.val)) ε)|}
  have mono : Monotone R := by
    rintro k l kl x ⟨i,hi⟩
    exact ⟨⟨i.val,by omega⟩,hi⟩
  have eq : allBad μ N ε γ = ⋃ k, R k := by
    rw [bad_eq_rational μ he]
    ext x; constructor
    · rintro ⟨B,h⟩
      obtain ⟨k,rfl⟩ := surj B
      exact mem_iUnion.mpr ⟨k,⟨k,by omega⟩,h⟩
    · intro h
      obtain ⟨k,i,hi⟩ := mem_iUnion.mp h
      exact ⟨e i.val,hi⟩
  change (Measure.pi _) (allBad μ N ε γ) ≤ _
  rw [eq,mono.measure_iUnion]
  exact iSup_le fun k => finite_bad_probability μ (fun i : Fin (k+1) => realBoard (e i.val)) ε hg hN

/-- The numerical condition holds for every sufficiently large integer. -/
theorem eventually_enough (n m : ℕ) {γ : ℝ} (hg : 0<γ) :
    ∀ᶠ N : ℕ in atTop, enough n m N γ := by
  let d := n*m+1
  let D : ℝ := 2*(n+m:ℕ)+1
  let a := γ^2/32
  have az : 0<a := by dsimp [a]; positivity
  have lim : Tendsto (fun N : ℕ => (N:ℝ)^d*exp (-a*N)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d:ℝ) a az).comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun N : ℕ => (2*D^d)*((N:ℝ)^d*exp (-a*N))) atTop (𝓝 0) := by
    simpa only [mul_zero] using lim.const_mul (2*D^d)
  have gr := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (16/γ^2)
  filter_upwards [eventually_ge_atTop 1, lim'.eventually_le_const (by norm_num : (0:ℝ)<1),gr] with N hpos h1 hh
  refine ⟨(div_le_iff₀ (by positivity : 0<γ^2)).mp hh,?_⟩
  have hN : 1≤(N:ℝ) := by exact_mod_cast hpos
  have dp : (0:ℝ) ≤ n+m := by positivity
  have base : 2*(N:ℝ)*(n+m)+1 ≤ D*N := by dsimp [D]; push_cast; nlinarith only [hN]
  have b := pow_le_pow_left₀ (by positivity) base d
  rw [mul_pow] at b
  have count : (traceCount n m N:ℝ) ≤ 2*D^d*N^d := by
    unfold traceCount; push_cast
    change 2*(2*(N:ℝ)*(n+m)+1)^d ≤ _
    linarith only [b]
  have cost := mul_le_mul_of_nonneg_right count (exp_pos (-a*N)).le
  have arg : -(N:ℝ)*γ^2/32 = -a*N := by dsimp [a]; ring
  rw [arg]
  exact cost.trans (by linarith only [h1])

/-- The same list size works for every positive tolerance and every report law. -/
theorem uniform_outputs_of_enough {ε γ : ℝ} (he : 0<ε) (hg : 0<γ) (hN : enough n m N γ)
    (μ : Measure (Report n m)) [IsProbabilityMeasure μ] :
    ∃ x : Fin N → Report n m, ∀ A, |empirical A ε x - μ.real (errors A ε)| ≤ γ := by
  by_contra! h
  have full : allBad μ N ε γ = univ := eq_univ_of_forall h
  have upper := iid_uniform_error μ he hg hN
  change (Measure.pi _) (allBad μ N ε γ) ≤ _ at upper
  rw [full,measure_univ] at upper
  norm_num at upper

theorem uniform_outputs {n m : ℕ} {ε γ : ℝ} (he : 0<ε) (hg : 0<γ) :
    ∃ N : ℕ, 0<N ∧ ∀ (μ : Measure (Report n m)) [IsProbabilityMeasure μ],
      ∃ x : Fin N → Report n m, ∀ A, |empirical A ε x - μ.real (errors A ε)| ≤ γ := by
  obtain ⟨N,hN⟩ := ((eventually_enough n m hg).and (eventually_gt_atTop 0)).exists
  exact ⟨N,hN.2,fun μ _ => uniform_outputs_of_enough he hg hN.1 μ⟩

end
end GameUniqueness.EquilibriumCertificates.ReportLottery
