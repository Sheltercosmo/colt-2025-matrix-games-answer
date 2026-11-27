import MatrixGames.FixedBoardSupportStrata
import MatrixGames.PoissonizedLaplaceAsymptotics

/-! The probability laws on the plane needed to apply the continuity theorem
for Laplace transforms, and the resulting fixed-board bounded tests. -/
namespace GameUniqueness.PoissonBridge
open Filter Set MeasureTheory ProbabilityTheory ActualSupport ActualDeletion
open scoped ENNReal NNReal Topology BoundedContinuousFunction

noncomputable def stateScores (N : ℕ) (z : State) : ℝ × ℝ :=
  (ambientScore N z.2 z.1.1,ambientScore N z.2 z.1.2.1)

theorem measurable_stateScores (N : ℕ) : Measurable (stateScores N) := by
  unfold stateScores ambientScore; fun_prop

noncomputable def positiveDimensionMass (n : ℕ) : ℝ := (1-Real.exp (-((n+1:ℕ):ℝ)))^2

theorem positiveDimensionMass_pos (n : ℕ) : 0 < positiveDimensionMass n := by
  apply sq_pos_of_pos
  apply sub_pos.mpr
  exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by exact_mod_cast Nat.succ_pos n))

theorem positiveDimensionMass_limit : Tendsto positiveDimensionMass atTop (𝓝 1) := by
  have H := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  simpa only [sub_zero,one_pow] using ((tendsto_const_nhds (x := (1:ℝ))).sub H).pow 2

noncomputable def normalized (μ : Measure ℝ) (n : ℕ) : Measure State :=
  ENNReal.ofReal (positiveDimensionMass n)⁻¹ • ensemble μ (n+1:ℕ) (n+1:ℕ)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (n : ℕ) : IsProbabilityMeasure (normalized μ n) := by
  constructor
  rw [normalized,Measure.smul_apply,ensemble_univ]
  change ENNReal.ofReal (positiveDimensionMass n)⁻¹ *
    (ENNReal.ofReal (1-Real.exp (-(n+1:ℕ):ℝ))*ENNReal.ofReal (1-Real.exp (-(n+1:ℕ):ℝ))) = 1
  rw [←pow_two,←ENNReal.ofReal_pow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Nat.cast_nonneg (n+1)))))]
  change ENNReal.ofReal (positiveDimensionMass n)⁻¹ * ENNReal.ofReal (positiveDimensionMass n)=1
  rw [←ENNReal.ofReal_mul (inv_nonneg.mpr (positiveDimensionMass_pos _).le),
    inv_mul_cancel₀ (positiveDimensionMass_pos _).ne',ENNReal.ofReal_one]

theorem integral_normalized (μ : Measure ℝ) (n : ℕ) (g : State → ℝ) :
    ∫ z, g z ∂normalized μ n = (positiveDimensionMass n)⁻¹ * ∫ z, g z ∂ensemble μ (n+1:ℕ) (n+1:ℕ) := by
  rw [normalized,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (positiveDimensionMass_pos _).le),smul_eq_mul]

noncomputable def mixedScores (μ : Measure ℝ) (n : ℕ) : Measure (ℝ × ℝ) :=
  (normalized μ n).map (stateScores (n+1))

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (n : ℕ) : IsProbabilityMeasure (mixedScores μ n) :=
  isProbabilityMeasure_map (measurable_stateScores _).aemeasurable

theorem mixedScores_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) (t s : ℝ) :
    Integrable (fun z : ℝ × ℝ => Real.exp (t*z.1+s*z.2)) (mixedScores μ n) := by
  unfold mixedScores
  have hm : Measurable (fun z : ℝ×ℝ => Real.exp (t*z.1+s*z.2)) := by fun_prop
  apply (integrable_map_measure hm.aestronglyMeasurable (measurable_stateScores _).aemeasurable).mpr
  exact (exp_linear_int_bound μ sym (n+1) (Nat.succ_pos n) t s).1.smul_measure ENNReal.ofReal_ne_top

theorem mixedScores_laplace (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (t s : ℝ) :
    Tendsto (fun n : ℕ => ∫ z, Real.exp (t*z.1+s*z.2) ∂mixedScores μ n) atTop
      (𝓝 (∫ z, Real.exp (t*z.1+s*z.2) ∂gaussianPair (1/2))) := by
  have hi := positiveDimensionMass_limit.inv₀ one_ne_zero
  have H := hi.mul ((mixed_laplace_limit μ sym t s).comp (tendsto_add_atTop_nat 1))
  rw [gaussian_pair_laplace]
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  rw [show (1/2:ℝ)*(t^2+s^2)/2=(t^2+s^2)/4 by ring]
  simp only [inv_one,one_mul] at H
  apply H.congr' (.of_forall fun n => ?_)
  unfold mixedScores
  rw [integral_map (measurable_stateScores _).aemeasurable
    (show AEStronglyMeasurable (fun z : ℝ × ℝ => Real.exp (t*z.1+s*z.2)) _ by apply Measurable.aestronglyMeasurable; fun_prop),
    integral_normalized]
  rfl

theorem stateWeight_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (N : ℕ) (hN : 0<N) :
    Integrable (stateWeight N) (ensemble μ N N) ∧ (∫ z, stateWeight N z ∂ensemble μ N N)=1 := by
  have H := congrArg (fun m : Measure State => m univ) (recover_fixed_law μ N hN)
  change ((ensemble μ N N).withDensity _) univ=(fixedLaw μ N) univ at H
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] at H
  have pos : ∀ᵐ z ∂ensemble μ N N, 0≤stateWeight N z := .of_forall fun z => ambientWeight_nonneg ..
  have i : Integrable (stateWeight N) (ensemble μ N N) :=
    ⟨(measurable_stateWeight N).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal pos).mpr (H.trans_lt (by simp))⟩
  exact ⟨i,by rw [←ofReal_integral_eq_lintegral_ofReal i pos] at H
              simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae pos),ENNReal.toReal_one] using congrArg ENNReal.toReal H⟩

/-- All bounded continuous tests of the actual fixed-square iid board from
weak convergence of the explicitly normalized mixed score probability law. -/
theorem fixed_board_of_mixed (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (mixed : ∀ h : (ℝ×ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ z, h z ∂mixedScores μ n) atTop
      (𝓝 (∫ z, h z ∂gaussianPair (1/2)))) (h : (ℝ×ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ b, h (stateScores (n+1) (boardState μ b)) ∂law μ (n+1) (n+1)) atTop
      (𝓝 (∫ z, h z ∂gaussianPair (1/4))) := by
  let N := fun n : ℕ => n+1
  have hr n := stateWeight_integral μ _ (Nat.succ_pos n)
  have mass : Tendsto (fun n => ∫ z, stateWeight (N n) z ∂normalized μ n) atTop (𝓝 1) := by
    dsimp only [N]
    simp_rw [integral_normalized,(hr _).2,mul_one]
    simpa using positiveDimensionMass_limit.inv₀ one_ne_zero
  have W := fixed_tests_of_mixed (normalized μ) N (tendsto_add_atTop_nat 1)
    (fun _ z => z.2) (fun _ z => z.1.1) (fun _ z => z.1.2.1)
    (fun n => stateScores (N n)) (fun n => stateWeight (N n)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun n => Measure.ae_smul_measure ((ensemble_scores μ sym (N n) (N n)).mono fun _ h => h.2.2) _)
    (fun n => measurable_stateScores _) (fun n => (hr n).1.smul_measure ENNReal.ofReal_ne_top) mass (by
      intro test
      apply (mixed test).congr' (.of_forall fun n => ?_)
      exact integral_map (measurable_stateScores _).aemeasurable test.continuous.measurable.aestronglyMeasurable) h
  have HW := positiveDimensionMass_limit.mul W
  rw [one_mul] at HW
  apply HW.congr' (.of_forall fun n => ?_)
  rw [integral_normalized,←mul_assoc,mul_inv_cancel₀ (positiveDimensionMass_pos n).ne',one_mul]
  let test := fun z => h (stateScores (N n) z)
  have ht : Measurable test := h.continuous.measurable.comp (measurable_stateScores _)
  change (∫ z, test z*stateWeight (N n) z ∂ensemble μ (N n) (N n)) = ∫ b, test (boardState μ b) ∂law μ (N n) (N n)
  rw [←integral_map (measurable_boardState μ _).aemeasurable ht.aestronglyMeasurable]
  change _ = ∫ z, test z ∂fixedLaw μ (N n)
  rw [←recover_fixed_law μ _ (Nat.succ_pos n),integral_withDensity_eq_integral_toReal_smul
    (measurable_stateWeight _).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [ENNReal.toReal_ofReal (show 0≤stateWeight n.succ z from ambientWeight_nonneg ..),smul_eq_mul,mul_comm]

end GameUniqueness.PoissonBridge
