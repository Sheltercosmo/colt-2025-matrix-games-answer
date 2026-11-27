import MatrixGames.EquilibriumCertificates.EmpiricalReportRisk

/-! An equal-weight quadrature rule for bounded test families with a finite ghost trace bound. -/
namespace GameUniqueness.EquilibriumCertificates.EnvironmentPrior
open Residual Contraction ReportLottery MeasureTheory Finset Real Set
open scoped BigOperators
noncomputable section
variable {I T : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype T] [Nonempty T] {N C : ℕ}

/-- The size C counts signed evaluation vectors on a double sample. It may be
far smaller than the cardinality of the original family of tests. -/
theorem compress_tests (μ : Measure I) [IsProbabilityMeasure μ] (f : T→I→ℝ)
    (tr : ∀ w : Fin N→I×I, ∃ W : Finset (Fin N→ℝ),
      (∀ s : T×Bool,(fun i => orient s.2 (f s.1 (w i).1 - f s.1 (w i).2))∈W) ∧
      (∀ v∈W,∀ i,|v i|≤1) ∧ W.card≤C)
    {a : ℝ} (ap : 0<a) (en : 4≤N*a^2) (ex : 2*C*exp (-(N:ℝ)*a^2/32)≤1) :
    ∃ z : Fin N→I, ∀ t, |(∑ i,f t (z i))/N- ∫ j,f t j ∂μ|≤a := by
  classical
  have np : 0<N := by
    by_contra! q
    have zz : N=0 := by omega
    norm_num [zz] at en
  let m (t : T) := ∫ j,f t j ∂μ
  let g (s : T×Bool) (i : I) := orient s.2 (f s.1 i-m s.1)
  have gzero (s : T×Bool) : (∫ j,g s j ∂μ)≤0 := by
    cases h : s.2 <;> simp [g,orient,h,m,integral_sub Integrable.of_finite (integrable_const _),
      integral_sub (integrable_const _) Integrable.of_finite]
  let u := N*a/4
  let rate := a/4
  have ratep : 0<rate := by dsimp [rate]; positivity
  have go (w : Fin N→I×I) :
      signMean peak (List.ofFn fun i s => g s (w i).1-g s (w i).2) 0 ≤
        u+C*exp (-rate*u+N*rate^2/2)/rate := by
    obtain ⟨W,hit,bd,sz⟩ := tr w
    apply (sign_mean_peak_bound _ W (fun s => ?_) bd u rate ratep).trans
    · exact (by gcongr)
    · convert hit s using 2
      cases v : s.2 <;> simp [g,orient,v] <;> ring
  have sym := paired_symmetrization (n:=N) μ g (fun t => measurable_of_countable _) (fun _ => Integrable.of_finite) 0 gzero
  simp only [mul_zero,zero_add] at sym
  let P := Measure.pi fun _ : Fin N => μ
  let val (z : Fin N→I) := peak fun s => ∑ i,g s (z i)
  obtain ⟨z,hz⟩ := exists_le_integral (μ:=P) (f:=val) Integrable.of_finite
  have hi := integral_mono (μ:=Measure.pi fun _ : Fin N => μ.prod μ) Integrable.of_finite (integrable_const _) go
  rw [integral_const,measureReal_univ_eq_one,one_smul] at hi
  have small : val z≤N*a := by
    refine (hz.trans (sym.trans hi)).trans ?_
    rw [show -rate*u+N*rate^2/2= -(N:ℝ)*a^2/32 by dsimp [rate,u]; ring]
    rw [←le_sub_iff_add_le',div_le_iff₀ ratep]
    dsimp [u,rate]
    nlinarith only [ex,en]
  refine ⟨z,fun t => ?_⟩
  let S := fun s => ∑ i,g s (z i)
  have ones (b : Bool) : S (t,b)≤N*a := (le_sup' S (mem_univ (t,b))).trans small
  have plus := ones true
  have minus := ones false
  simp only [S,g,orient,if_true,Bool.false_eq_true,if_false,sum_neg_distrib,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at plus minus
  have nz : 0<(N:ℝ) := by exact_mod_cast np
  change |_/N-m t|≤a
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ nz]
    linarith only [minus]
  · rw [sub_le_iff_le_add',div_le_iff₀ nz]
    linarith only [plus]

end
end GameUniqueness.EquilibriumCertificates.EnvironmentPrior
