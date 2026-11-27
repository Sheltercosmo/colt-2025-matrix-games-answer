import MatrixGames.EquilibriumCertificates.GaussianLearnerBudget
import MatrixGames.EquilibriumCertificates.GaussianPilotExperiment

/-! # Typical conditional cost from the error probability of the first sweep

The procedure has a correctness guarantee at every board. The typical-board
estimate only uses the distribution of the first empirical game.
-/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Holdout
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

def boardPrior (n : ℕ) (μ σ : ℝ) := Measure.pi fun _ : Cell n n => gaussianReal μ (BlockContrast.sqNN σ)

instance (n : ℕ) (μ σ : ℝ) : IsProbabilityMeasure (boardPrior n μ σ) := by
  unfold boardPrior; infer_instance

def pilotProbability (n : ℕ) [NeZero n] (η : ℝ) (hp : 0<η) (δ ε : ℝ) (A : Cell n n→ℝ) :=
  (law (physicalGaussianCells (boardOf A) η hp))
    (poorPilot (boardOf A) ε (training n (BlockContrast.sqNN η) ε δ))

theorem markov_boards {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (f : Ω → ℝ≥0∞) (mf : Measurable f) (n : ℕ) (hn : 0<n) {b : ℝ} (hb : 0≤b)
    (avg : (∫⁻ A,f A ∂ν) ≤ ENNReal.ofReal b) :
    ν.real {A | ENNReal.ofReal (1/(n:ℝ)) < f A} ≤ n*b := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  let u := ENNReal.ofReal (1/(n:ℝ))
  have pos : 0<u := ENNReal.ofReal_pos.mpr (by positivity)
  have est := (mul_meas_ge_le_lintegral mf u).trans avg
  have lift := ENNReal.toReal_mono ENNReal.ofReal_ne_top est
  rw [ENNReal.toReal_ofReal hb,ENNReal.toReal_mul] at lift
  have val : u.toReal=1/(n:ℝ) := ENNReal.toReal_ofReal (by positivity)
  rw [val] at lift
  have mono := measureReal_mono (μ:=ν) (show {A | u<f A} ⊆ {A | u≤f A} from fun x h => (show u<f x from h).le) (measure_ne_top _ _)
  apply mono.trans
  change (ν {A | u≤f A}).toReal ≤ _
  rw [one_div,←div_eq_inv_mul] at lift
  linarith only [(div_le_iff₀ np).mp lift]

private theorem count_times_tail (C c : ℝ) (hc : 0<c) :
    Tendsto (fun n : ℕ => (n:ℝ)*(C*exp (-c*n) + 1/(n:ℝ)^4)) atTop (𝓝 0) := by
  have ex := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  have pw : Tendsto (fun n : ℕ => ((n:ℝ)^3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 3≠0)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have h := ex.add pw
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  simp only [Function.comp_def,rpow_one,Pi.add_apply] 
  field_simp
  ring

/-- A quantitative pilot estimate under the joint prior and observations
implies the claimed upper bound for the conditional expected stopping time. -/
theorem typical_upper_of_pilot (μ σ η δ : ℝ) (hp : 0<η) (hd : 0<δ) (small : δ≤1)
    (ε : ℕ→ℝ) (ep : ∀ n,0<ε n) (rate : Tendsto (fun n : ℕ => ε n*sqrt n) atTop (𝓝 0))
    (C c : ℝ) (hC : 0≤C) (hc : 0<c)
    (mf : ∀ n, Measurable (pilotProbability (n+1) η hp δ (ε (n+1))))
    (joint : ∀ᶠ n : ℕ in atTop, let N := n+1
      (∫⁻ A, pilotProbability N η hp δ (ε N) A ∂boardPrior N μ σ) ≤
        ENNReal.ofReal (C*exp (-c*N) + (N:ℝ)^2*exp (-((N:ℝ)*
          training N (BlockContrast.sqNN η) (ε N) δ*(ε N)^2)/(1024*η^2)))) :
    Tendsto (fun n : ℕ => let N := n+1
      (boardPrior N μ σ).real {A | ENNReal.ofReal (100000*gaussianBudget N η (ε N)) <
        expected (commonRule N (BlockContrast.sqNN η) (ε N) δ) (physicalGaussianCells (boardOf A) η hp)})
      atTop (𝓝 0) := by
  let v := BlockContrast.sqNN η
  have vp : 0<v := (sq_pos_of_pos hp : 0<η^2)
  have cost := (tendsto_add_atTop_nat 1).eventually (cost_on_easy_boards η δ hp hd small ε ep rate)
  have bound := (count_times_tail C c hc).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ bound
  filter_upwards [joint,cost] with n tail ready
  let N := n+1
  have np : (0:ℝ)<N := by exact_mod_cast Nat.succ_pos n
  have ex := training_tail N v vp (ep N) hd small
  have ex' : (N:ℝ)^2*exp (-((N:ℝ)*training N v (ε N) δ*(ε N)^2)/(1024*η^2)) ≤ 1/(N:ℝ)^4 := by
    refine (mul_le_mul_of_nonneg_left ex (sq_nonneg _)).trans ?_
    apply le_trans _ (inverse_degree N hd small)
    have pos : 0<confidenceBase N δ := by unfold confidenceBase; positivity
    nlinarith only [mul_nonneg (sq_nonneg (N:ℝ)) (one_div_pos.mpr pos).le]
  have avg := tail.trans (ENNReal.ofReal_le_ofReal (add_le_add_left ex' _))
  have mark := markov_boards (boardPrior N μ σ) (pilotProbability N η hp δ (ε N)) (mf n)
    N (Nat.succ_pos n) (by positivity) avg
  refine (measureReal_mono (μ:=boardPrior N μ σ) ?_ (measure_ne_top _ _)).trans mark
  intro A expensive
  change ENNReal.ofReal (1/(N:ℝ)) < pilotProbability N η hp δ (ε N) A
  apply lt_of_not_ge
  intro cheap
  exact (not_lt_of_ge (ready (boardOf A) (physicalGaussianCells (boardOf A) η hp) cheap)) expensive


/-- One procedure attains the Gaussian discovery budget on typical boards.
Its inputs are the dimension, accuracy, confidence and observation scale. -/
theorem typical_gaussian_board_upper (μ σ η δ : ℝ) (sp : 0<σ) (hp : 0<η) (hd : 0<δ) (small : δ≤1/10)
    (ε : ℕ→ℝ) (ep : ∀ n,0<ε n) (rate : Tendsto (fun n : ℕ => ε n*sqrt n) atTop (𝓝 0)) :
    (∀ n : ℕ, globallyCorrect (commonRule (n+1) (BlockContrast.sqNN η) (ε (n+1)) δ)
      (BlockContrast.sqNN η) (ε (n+1)) δ) ∧
    Tendsto (fun n : ℕ => let N := n+1
      (boardPrior N μ σ).real {A | ENNReal.ofReal (100000*gaussianBudget N η (ε N)) <
        expected (commonRule N (BlockContrast.sqNN η) (ε N) δ) (physicalGaussianCells (boardOf A) η hp)})
      atTop (𝓝 0) := by
  have sd : δ≤1 := by linarith
  have vp : 0<BlockContrast.sqNN η := (sq_pos_of_pos hp : 0<η^2)
  refine ⟨fun n => commonRule_correct (n+1) _ vp (ep _) hd sd,?_⟩
  obtain ⟨C,hC,c,hc,tail⟩ := GaussianPilot.pilot_risk_bound
  apply typical_upper_of_pilot μ σ η δ hp hd sd ε ep rate C c hC.le hc
    (fun n => GaussianPilot.pilot_risk_measurable η hp _ (Nat.succ_pos _) _)
  filter_upwards [tail] with n hs
  simpa only [Nat.cast_add,Nat.cast_one] using hs μ σ η (ε (n+1)) sp hp (ep _) _ (Nat.succ_pos _)

/-- The typical Gaussian cost of discovering an equilibrium, jointly giving
the universal converse and one prior-independent attaining procedure. -/
theorem typical_gaussian_learning (μ σ η δ : ℝ) (sp : 0<σ) (hp : 0<η) (hd : 0<δ) (small : δ≤1/10)
    (ε : ℕ→ℝ) (ep : ∀ n,0<ε n) (rate : Tendsto (fun n : ℕ => ε n*sqrt n) atTop (𝓝 0)) :
    (∀ (P : ∀ n, Rule (n+1) (n+1)),
      (∀ n, globallyCorrect (P n) (BlockContrast.sqNN η) (ε (n+1)) δ) →
      Tendsto (fun n : ℕ => let N := n+1
        (boardPrior N μ σ).real {A | expected (P n) (physicalGaussianCells (boardOf A) η hp) <
          ENNReal.ofReal (gaussianBudget N η (ε N)/536870912)}) atTop (𝓝 0)) ∧
    (∀ n : ℕ, globallyCorrect (commonRule (n+1) (BlockContrast.sqNN η) (ε (n+1)) δ)
        (BlockContrast.sqNN η) (ε (n+1)) δ) ∧
    Tendsto (fun n : ℕ => let N := n+1
      (boardPrior N μ σ).real {A | ENNReal.ofReal (100000*gaussianBudget N η (ε N)) <
        expected (commonRule N (BlockContrast.sqNN η) (ε N) δ) (physicalGaussianCells (boardOf A) η hp)})
      atTop (𝓝 0) :=
  ⟨typical_gaussian_board_lower μ σ η δ sp hp small ε ep rate,
    typical_gaussian_board_upper μ σ η δ sp hp hd small ε ep rate⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Holdout
