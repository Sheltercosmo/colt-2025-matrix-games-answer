import MatrixGames.EquilibriumCertificates.CompetitivePriorApproximation

/-! # The exact price of adaptation as a limit of finite-prior Bellman values -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open Filter Topology BlockContrast
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
variable {η : ℚ} {ε δ : ℝ}

/-- The finite-prior prices approach the true infimum of the worst relative
query cost of one globally correct procedure. The same calibration works
for arbitrary payoff matrices and all independent sub-Gaussian cell laws. -/
theorem competitive_prior_limit (ep : 0<η) (he : 0<ε) (hd : 0<δ) (h1 : δ<1)
    (γ : ℕ→ℝ) (gp : ∀ j,0<γ j) (shrink : Tendsto γ atTop (𝓝 0)) :
    ∃ p : ℕ→LatticeParameters,
      Tendsto (fun j => (p j).priorValue (n:=n) (m:=m) ep ε δ (γ j)) atTop
        (𝓝 (competitive n m (sqNN (η:ℝ)) ε δ)) := by
  let c := sqNN (η:ℝ)
  let R := competitive n m c ε δ
  have cp : 0<c := sq_pos_of_pos (show 0<(η:ℝ) by exact_mod_cast ep)
  have finite : R≠⊤ := competitive_finite cp he hd h1
  have floor := fun A : Fin n→Fin m→ℝ => uniform_pointwise_floor A cp he hd h1
  choose p fit using fun j => calibrated_lattice_level ep he hd.le h1 (gp j) floor
  obtain ⟨Q,U,un,backup,cost⟩ := fixed_cost_backup (n:=n) (m:=m) cp he hd
  let V (j : ℕ) := (p j).priorValue (n:=n) (m:=m) ep ε δ (γ j)
  have bounds := fun j => prior_value_bounds (p j) ep he hd h1 (gp j) (fit j) un backup cost
  let upper (x : ℝ) := (1+x)*(R.toReal+x)+x
  let lower (x : ℝ) := (R.toReal-8*x/δ*U/(1-δ))/(1+x)-2*x
  have up : ContinuousAt upper 0 := by dsimp [upper]; fun_prop
  have lo : ContinuousAt lower 0 := by dsimp [lower]; fun_prop (disch := positivity)
  have tends : Tendsto (fun j => (V j).toReal) atTop (𝓝 R.toReal) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=lower ∘ γ) (h:=upper ∘ γ)
    · simpa [lower] using lo.tendsto.comp shrink
    · simpa [upper] using up.tendsto.comp shrink
    · exact fun j => (bounds j).2.2
    · exact fun j => (bounds j).2.1
  refine ⟨p,?_⟩
  have h := ENNReal.tendsto_ofReal tends
  simpa only [ENNReal.ofReal_toReal finite,ENNReal.ofReal_toReal (bounds _).1,V,R,c] using h

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
