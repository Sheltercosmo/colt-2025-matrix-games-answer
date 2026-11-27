import MatrixGames.FiniteAndAsymptoticGameLaws
import MatrixGames.VarianceNormalizedGameLimits
import MatrixGames.ExponentialStrategyUniqueness
import MatrixGames.SupportSelectionVariance
import MatrixGames.OptimalWeightTransport
import MatrixGames.SingularityToTieUpperBound

/-! End-to-end results on the unperturbed iid boards, at every atomic mass. -/
namespace GameUniqueness.IidTheory
open MeasureTheory ProbabilityTheory Filter Real ActualDeletion BothSupportFluctuations
open scoped Topology ENNReal

/-- In every admissible dimension the real moment integral denotes a finite
expectation. Positive scale changes preserve the full finite-size range. -/
theorem standardized_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun x : ℝ => x^2) μ) {N : ℕ} (hN : 0<N)
    (σ : ℝ) (hσ : 0<σ) (s : ℝ) (hs : 0≤s) (hsN : s≤(2*N:ℕ)) :
    Integrable (fun b => |(N:ℝ)*boardValue hN b/σ|^s) (iidColumns μ N) := by
  letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  let v := boardValue hN
  have h := (iid_absolute_endpoint_moment μ hN h₂).1
  have hi : Integrable (fun b => |v b|^s) (iidColumns μ N) := by
    apply ((integrable_const (1:ℝ)).add h).mono'
      (((Real.continuous_rpow_const hs).measurable.comp
        (continuous_abs.measurable.comp (measurable_boardValue hN))).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro b
    change ‖|v b|^s‖ ≤ 1+|v b|^(2*N)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hl : |v b| ≤ 1
    · exact (Real.rpow_le_one (abs_nonneg _) hl hs).trans
        (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))
    · rw [←Real.rpow_natCast]
      have hu := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hl) hsN
      linarith
  have he (b) : |(N:ℝ)*v b/σ|^s = ((N:ℝ)/σ)^s * |v b|^s := by
    rw [show (N:ℝ)*v b/σ = ((N:ℝ)/σ)*v b by ring,abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) hσ.le),
      Real.mul_rpow (div_nonneg (Nat.cast_nonneg N) hσ.le) (abs_nonneg _)]
  exact (hi.const_mul _).congr (.of_forall fun b => (he b).symm)

/-- The support in the interval ranges over every exact optimum of either
player. Joint convergence uses the actual payoffs at the same board size. -/
structure Conclusions (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) : Prop where
  finite_and_scores : GameTheory μ
  value : UniversalGame.ValueLimits μ σ
  original : GameFluctuations.Limits μ σ
  moments_finite : ∀ (N : ℕ) (hN : 0<N) (s : ℝ), 0≤s → s≤(2*N:ℕ) →
    Integrable (fun b => |(N:ℝ)*boardValue hN b/σ|^s) (iidColumns μ N)
  all_choices : ∀ x y : (n : ℕ) → Selection n,
    Tendsto (fun n : ℕ => tripleLaw μ (x n) (y n) σ) atTop (𝓝 tripleTarget)
  all_support_variances : ∀ x : (n : ℕ) → Selection n,
    Tendsto (fun n : ℕ => variance (fun z => ((x n).size z:ℝ)) (law μ (n+1) (n+1))/(n+1:ℕ))
      atTop (𝓝 (1/8))
  fixed_surplus : SurplusSupportVariance.fixedSurplus μ
  simplex_weights : ∀ ε : ℝ, 0<ε → ∃ C>0, ∃ c>0, ∀ᶠ n : ℕ in atTop,
    (law μ (n+1) (n+1)).real {z | ∃ w,
      (RowOptimalAt (ActualSupport.readBoard z) (Selector.v (ActualSupport.readBoard z)) w ∨
       ColOptimalAt (ActualSupport.readBoard z) (Selector.v (ActualSupport.readBoard z)) w) ∧
      ¬(SimplexShape.close w ε ∧ |(n+1:ℕ)*Residual.energy w-π|<ε)} ≤ C*exp (-c*(n+1))
  unique : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ N : ℕ, 0<N →
    (law μ N N).real (badBoards N) ≤ C*exp (-c*N)
  simplex_wasserstein_two : ∀ ε : ℝ, 0<ε → ∃ C>0, ∃ c>0, ∀ᶠ n : ℕ in atTop,
    (law μ (n+1) (n+1)).real {z | ∃ w,
      (RowOptimalAt (ActualSupport.readBoard z) (Selector.v (ActualSupport.readBoard z)) w ∨
       ColOptimalAt (ActualSupport.readBoard z) (Selector.v (ActualSupport.readBoard z)) w) ∧
      ¬SimplexTransport.close w ε} ≤ C*exp (-c*(n+1))
  zero_width : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ n : ℕ,
    (law μ (n+1) (n+1)).real {z | SupportRange.smallest z < SupportRange.largest z} ≤
      C*exp (-c*(n+1))
  rectangular_ties : ∃ c>0, ∃ C>0, ∀ (m n : ℕ) (hm : 0<m) (hn : 0<n),
    (RectangularBand.iid μ m n).real {A | RectangularBand.boardValue hm hn A=0} ≤
      C*exp (-c*((m:ℝ)+n))
  square_singularity : ∃ c>0, ∃ C>0, ∀ N : ℕ,
    (iidColumns μ N).real (TieRates.singular N) ≤ C*exp (-c*N)
  all_supports : ∀ ε : ℝ, 0 < ε →
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, let N := n+1
      (law μ N N).real {z |
        SupportRange.smallest z + 2*AtomicBridge.discreteGapBound N < SupportRange.largest z ∨
        (SupportRange.smallest z:ℝ) < (1/2-ε)*N ∨ (1/2+ε)*N < (SupportRange.largest z:ℝ)} ≤
        C*exp (-c*N)

theorem of_iid (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0<σ)
    (var : (∫ x : ℝ, x^2 ∂μ)=σ^2) : Conclusions μ σ := by
  have hv : 0<∫ x : ℝ, x^2 ∂μ := var ▸ sq_pos_of_pos hσ
  have fixed := UnconditionalAtomicLimits.fixed_surplus μ sym h₂ σ hσ var
  refine ⟨iid_game_theory μ, UniversalGame.value μ sym h₂ σ hσ var,
    ScreenedSurplus.limits_of_fixed μ sym h₂ σ hσ var fixed,
    fun N hN s hs hsN => standardized_integrable μ h₂ hN σ hσ s hs hsN,
    AtomicSupportTransfer.selections_of_surplus μ sym h₂ σ hσ var
      (SurplusSupportVariance.small_of_fixed μ fixed),
    SelectionVariance.selection_variance μ sym h₂ σ hσ var,fixed,SimplexShape.all μ sym h₂ σ hσ var,
    ExactOptimalStrategies.exponential_nonunique μ sym h₂ hv,SimplexTransport.all μ sym h₂ σ hσ var,?_,
    SharpTieUpper.exponential_sum μ sym h₂ hv,ZeroValueDecay.singularity μ sym h₂ hv,
    AtomicBridge.general_support_window μ sym (RectangularDefect.ne_dirac_zero_of_second_pos μ hv)⟩
  obtain ⟨c,hc,C,hC,H⟩ := ExactOptimalStrategies.exponential_unique_equal_support μ sym h₂ hv
  refine ⟨c,hc,C,hC,fun n => ?_⟩
  simpa using (SupportRange.width_failure_le (n:=n+1) μ 0).trans (H (n+1) (Nat.succ_pos n))

/-- Intrinsic entry-law version using the standard deviation of the payoff
itself. The only excluded symmetric law is the point mass at zero. -/
theorem of_nondegenerate (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (nz : μ ≠ Measure.dirac 0) :
    0<variance id μ ∧ Conclusions μ (sqrt (variance id μ)) := by
  have mp : MemLp (id : ℝ → ℝ) 2 μ := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 h₂
  have var : variance id μ = ∫ x : ℝ, x^2 ∂μ := by
    rw [variance_def' mp]
    change (∫ x : ℝ, x^2 ∂μ) - (∫ x : ℝ, x ∂μ)^2 = _
    rw [PayoffLaws.mean_zero μ sym]
    ring
  have pos : 0<∫ x : ℝ, x^2 ∂μ := by
    by_contra! h
    have e := (integral_eq_zero_iff_of_nonneg (fun x : ℝ => sq_nonneg x) h₂).mp
      (le_antisymm h (integral_nonneg (fun x : ℝ => sq_nonneg x)))
    have ae : (id : ℝ → ℝ) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [e] with x hx
      change x^2=0 at hx
      simpa using hx
    exact nz (by simpa [Measure.map_const] using Measure.map_congr ae)
  exact ⟨var ▸ pos,of_iid μ sym h₂ _ (sqrt_pos.mpr (var ▸ pos))
    (by rw [var,sq_sqrt pos.le])⟩

/-- The fair Bernoulli board, with no hypotheses supplied by the caller. -/
theorem fair_signs : Conclusions SymmetricEndpoint.fairSigns 1 :=
  of_iid _ SymmetricEndpoint.fairSigns_symmetric UniversalGame.fair_second.1 1
    zero_lt_one UniversalGame.fair_second.2

/-- A fixed atom makes exponential order optimal for the event of multiple
exact strategy vectors at positive variance. -/
theorem atomic_nonunique_sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hv : 0<∫ x : ℝ,x^2 ∂μ)
    (a : ℝ) (hp : 0<μ.real {a}) :
    ∃ d>0, ∃ c>0, ∃ C>0, ∀ N : ℕ, 2≤N →
      exp (-d*N) ≤ (law μ N N).real (badBoards N) ∧
      (law μ N N).real (badBoards N) ≤ C*exp (-c*N) := by
  obtain ⟨c,hc,C,hC,H⟩ := ExactOptimalStrategies.exponential_nonunique μ sym h₂ hv
  let p := μ.real {a}
  have h1 : p≤1 := measureReal_le_one
  have hl : log p≤0 := log_nonpos hp.le h1
  refine ⟨1-3*log p,by linarith,c,hc,C,hC,fun N hN => ⟨?_,H N (by omega)⟩⟩
  have hf : law μ N N (badBoards N)≠∞ := measure_ne_top _ _
  have lower := ENNReal.toReal_mono hf (iid_cross_lower μ a hN)
  rw [ENNReal.toReal_pow] at lower
  apply le_trans _ lower
  change exp (-(1-3*log p)*(N:ℝ)) ≤ p^(3*N-2)
  apply le_trans _ (pow_le_pow_of_le_one hp.le h1 (Nat.sub_le (3*N) 2))
  rw [←exp_log hp,←exp_nat_mul]
  apply exp_le_exp.mpr
  change -(1-3*log p)*(N:ℝ) ≤ ((3*N:ℕ):ℝ)*log p
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) N]

/-- At variance zero all boards drawn from the centered law are degenerate. -/
theorem zero_payoff_nonunique (n : ℕ) (hn : 2≤n) :
    (law (Measure.dirac (0:ℝ)) n n).real (badBoards n)=1 := by
  apply le_antisymm measureReal_le_one
  have h := iid_bad_measure_lower (Measure.dirac (0:ℝ)) 0 hn
  have b : (1:ℝ≥0∞)≤law (Measure.dirac (0:ℝ)) n n (badBoards n) := by simpa [law] using h
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (measure_ne_top _ _) b

end GameUniqueness.IidTheory
