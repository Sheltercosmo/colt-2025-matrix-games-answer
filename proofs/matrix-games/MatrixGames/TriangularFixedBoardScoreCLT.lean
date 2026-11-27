import MatrixGames.FixedBoardScoreCLT

/-! The fixed-board score CLT is uniform in the symmetric atomless
entry law, so smoothings can be chosen arbitrarily small at each dimension. -/
namespace GameUniqueness.PoissonBridge
open Set Filter MeasureTheory ProbabilityTheory ActualSupport ActualDeletion
open scoped Topology BoundedContinuousFunction NNReal

private noncomputable def E (N : ℕ) (t s : ℝ) := Real.exp (correction N t+correction N s)
private noncomputable def shiftBound (N : ℕ) (t s : ℝ) :=
  E N (t+1) s+E N (t-1) s+(E N t (s+1)+E N t (s-1))
private noncomputable def normalizer (N : ℕ) (t s : ℝ) :=
  (1-Real.exp (-(intensity N (t/Real.sqrt N):ℝ)))*(1-Real.exp (-(intensity N (s/Real.sqrt N):ℝ)))

/-- The finite error estimate has no distribution-dependent constants. -/
theorem uniform_laplace_error (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (N : ℕ) (hN : 0<N) (t s : ℝ) :
    let C := correction N t+correction N s
    |normalizer N t s-Real.exp (-C/2)*(∫ z, Real.exp (linearStat N t s z) ∂ensemble μ N N)| ≤
      C/Real.sqrt N * shiftBound N t s := by
  let C := correction N t+correction N s
  let J := jointLog N N (t/Real.sqrt N) (s/Real.sqrt N)
  let L := fun z => Real.exp (linearStat N t s z)
  have H := exp_linear_int_bound μ sym N hN
  have hj : Integrable (fun z => Real.exp (J z)) (ensemble μ N N) := laplace_integrable ..
  have hs : Integrable (shifted N t s) (ensemble μ N N) :=
    ((H (t+1) s).1.add (H (t-1) s).1).add ((H t (s+1)).1.add (H t (s-1)).1)
  have hb : (∫ z, shifted N t s z ∂ensemble μ N N) ≤ shiftBound N t s := by
    have h1 : Integrable (fun z => Real.exp (linearStat N (t+1) s z)+Real.exp (linearStat N (t-1) s z)) (ensemble μ N N) :=
      (H (t+1) s).1.add (H (t-1) s).1
    have h2 : Integrable (fun z => Real.exp (linearStat N t (s+1) z)+Real.exp (linearStat N t (s-1) z)) (ensemble μ N N) :=
      (H t (s+1)).1.add (H t (s-1)).1
    unfold shifted
    rw [integral_add h1 h2,integral_add (H (t+1) s).1 (H (t-1) s).1,
      integral_add (H t (s+1)).1 (H t (s-1)).1]
    exact add_le_add (add_le_add (H (t+1) s).2 (H (t-1) s).2) (add_le_add (H t (s+1)).2 (H t (s-1)).2)
  change |normalizer N t s - Real.exp (-C/2)*(∫ z, L z ∂ensemble μ N N)|≤ _
  rw [show normalizer N t s = ∫ z, Real.exp (J z) ∂ensemble μ N N from (real_laplace ..).symm,
    ←integral_const_mul,←integral_sub hj ((H t s).1.const_mul _)]
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ z, (C/Real.sqrt N)*shifted N t s z ∂ensemble μ N N := by
      apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hs.const_mul _)
      filter_upwards [ensemble_scores μ sym N N] with z hz
      exact point_error N hN t s z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (div_nonneg (add_nonneg (correction_nonneg ..) (correction_nonneg ..))
        (Real.sqrt_nonneg _))

theorem triangular_laplace (μ : ℕ → Measure ℝ) [∀n, IsProbabilityMeasure (μ n)] [∀n, NoAtoms (μ n)]
    (sym : ∀ n, MeasurePreserving (fun x : ℝ => -x) (μ n) (μ n)) (t s : ℝ) :
    Tendsto (fun n => ∫ z, Real.exp (t*z.1+s*z.2) ∂mixedScores (μ n) n) atTop
      (𝓝 (∫ z, Real.exp (t*z.1+s*z.2) ∂gaussianPair (1/2))) := by
  let N := fun n : ℕ => n+1
  let C := fun n => correction (N n) t+correction (N n) s
  let c := (t^2+s^2)/2
  have grow : Tendsto N atTop atTop := tendsto_add_atTop_nat 1
  have limC : Tendsto C atTop (𝓝 c) := by
    dsimp only [c]; rw [add_div]; exact ((correction_limit t).add (correction_limit s)).comp grow
  have sqtop : Tendsto (fun n => Real.sqrt (N n)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0<1/(2:ℝ))).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp grow)
  have elim (a b : ℝ) : Tendsto (fun n => E (N n) a b) atTop (𝓝 (Real.exp (a^2/2+b^2/2))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (((correction_limit a).add (correction_limit b)).comp grow)
  have bnd := ((elim (t+1) s).add (elim (t-1) s)).add ((elim t (s+1)).add (elim t (s-1)))
  have Rlim : Tendsto (fun n => C n/Real.sqrt (N n)*shiftBound (N n) t s) atTop (𝓝 0) := by
    simpa only [zero_mul] using (limC.div_atTop sqtop).mul bnd
  let L := fun n => ∫ z, Real.exp (linearStat (N n) t s z) ∂ensemble (μ n) (N n) (N n)
  have err : Tendsto (fun n => normalizer (N n) t s-Real.exp (-C n/2)*L n) atTop (𝓝 0) :=
    squeeze_zero_norm' (.of_forall fun n => uniform_laplace_error (μ n) (sym n) _ (Nat.succ_pos n) t s) Rlim
  have poslim (a : ℝ) : Tendsto (fun n => 1-Real.exp (-(intensity (N n) (a/Real.sqrt (N n)):ℝ))) atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds (x := a) |>.div_atTop sqtop)
    have I := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp grow).atTop_mul_pos (Real.exp_pos 0) h
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp I)
  have Z : Tendsto (fun n => normalizer (N n) t s) atTop (𝓝 1) := by simpa using (poslim t).mul (poslim s)
  have hh := (Z.sub err).div (Real.continuous_exp.continuousAt.tendsto.comp (limC.neg.div_const 2)) (Real.exp_ne_zero _)
  have H := (positiveDimensionMass_limit.inv₀ one_ne_zero).mul hh
  simp only [sub_zero,inv_one,one_mul] at H
  rw [gaussian_pair_laplace,show Real.exp (((1/2:ℝ≥0):ℝ)*(t^2+s^2)/2) = 1/Real.exp (-c/2) by
    rw [one_div (Real.exp _),←Real.exp_neg]; dsimp [c]; congr 1; norm_num; ring]
  apply H.congr' (.of_forall fun n => ?_)
  have hm : Measurable (fun z : ℝ×ℝ => Real.exp (t*z.1+s*z.2)) := by fun_prop
  unfold mixedScores normalized
  rw [integral_map (measurable_stateScores _).aemeasurable hm.aestronglyMeasurable,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (positiveDimensionMass_pos _).le),smul_eq_mul]
  change _ * ((normalizer (N n) t s-(normalizer (N n) t s-Real.exp (-C n/2)*L n))/Real.exp (-C n/2)) = _ * L n
  rw [sub_sub_cancel,mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

theorem triangular_fixed_tests (μ : ℕ → Measure ℝ) [∀n, IsProbabilityMeasure (μ n)] [∀n, NoAtoms (μ n)]
    (sym : ∀ n, MeasurePreserving (fun x : ℝ => -x) (μ n) (μ n)) (h : (ℝ×ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ b, h (stateScores (n+1) (boardState (μ n) b)) ∂law (μ n) (n+1) (n+1)) atTop
      (𝓝 (∫ z, h z ∂gaussianPair (1/4))) := by
  let N := fun n : ℕ => n+1
  have hr n := stateWeight_integral (μ n) _ (Nat.succ_pos n)
  have mass : Tendsto (fun n => ∫ z, stateWeight (N n) z ∂normalized (μ n) n) atTop (𝓝 1) := by
    dsimp only [N]
    simp_rw [integral_normalized,(hr _).2,mul_one]
    simpa using positiveDimensionMass_limit.inv₀ one_ne_zero
  have base := Curtiss.weak_of_laplace (fun n => mixedScores (μ n) n) (gaussianPair (1/2))
    (fun n => mixedScores_integrable (μ n) (sym n) n) (gaussian_pair_laplace_integrable _) (triangular_laplace μ sym)
  have W := fixed_tests_of_mixed (fun n => normalized (μ n) n) N (tendsto_add_atTop_nat 1)
    (fun _ z => z.2) (fun _ z => z.1.1) (fun _ z => z.1.2.1)
    (fun n => stateScores (N n)) (fun n => stateWeight (N n)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun n => Measure.ae_smul_measure ((ensemble_scores (μ n) (sym n) (N n) (N n)).mono fun _ hz => hz.2.2) _)
    (fun n => measurable_stateScores _) (fun n => (hr n).1.smul_measure ENNReal.ofReal_ne_top) mass (by
      intro test
      apply (base test).congr' (.of_forall fun n => ?_)
      exact integral_map (measurable_stateScores _).aemeasurable test.continuous.measurable.aestronglyMeasurable) h
  have HW := positiveDimensionMass_limit.mul W
  rw [one_mul] at HW
  apply HW.congr' (.of_forall fun n => ?_)
  rw [integral_normalized,←mul_assoc,mul_inv_cancel₀ (positiveDimensionMass_pos n).ne',one_mul]
  let test := fun z => h (stateScores (N n) z)
  have ht : Measurable test := h.continuous.measurable.comp (measurable_stateScores _)
  change (∫ z, test z*stateWeight (N n) z ∂ensemble (μ n) (N n) (N n)) =
    ∫ b, test (boardState (μ n) b) ∂law (μ n) (N n) (N n)
  rw [←integral_map (measurable_boardState (μ n) _).aemeasurable ht.aestronglyMeasurable]
  change _ = ∫ z, test z ∂fixedLaw (μ n) (N n)
  rw [←recover_fixed_law (μ n) _ (Nat.succ_pos n),integral_withDensity_eq_integral_toReal_smul
    (measurable_stateWeight _).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [ENNReal.toReal_ofReal (show 0≤stateWeight n.succ z from ambientWeight_nonneg ..),smul_eq_mul,mul_comm]

/-- Uniformity over all atomless symmetric entry distributions: no continuity
of the laws in dimension, Lindeberg condition, or moment bound is required. -/
theorem triangular_fixed_clt (μ : ℕ → Measure ℝ) [∀n, IsProbabilityMeasure (μ n)] [∀n, NoAtoms (μ n)]
    (sym : ∀ n, MeasurePreserving (fun x : ℝ => -x) (μ n) (μ n)) :
    Tendsto (fun n : ℕ => boardScoreLaw (μ n) (n+1)) atTop
      (𝓝 (⟨gaussianPair (1/4),inferInstance⟩ : ProbabilityMeasure (ℝ×ℝ))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro h
  apply (triangular_fixed_tests μ sym h).congr' (.of_forall fun n => ?_)
  exact (integral_map ((measurable_stateScores _).comp (measurable_boardState (μ n) _)).aemeasurable
    h.continuous.measurable.aestronglyMeasurable).symm

end GameUniqueness.PoissonBridge
