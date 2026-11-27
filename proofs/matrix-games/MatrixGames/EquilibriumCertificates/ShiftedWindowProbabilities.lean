import MatrixGames.EquilibriumCertificates.FiniteWindowProbabilities

/-! # Moving the target board in a finite window experiment

A fixed table of centered atom laws can be used at both boards. Translating
a cell by at most κ before uniform jitter changes any binned test by at
most κ/(2r). The origin of the window is arbitrary and common to both.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory UniformSmoothing NoiseNet NoiseTables
open scoped BigOperators NNReal ENNReal
noncomputable section
variable {n m : ℕ}

theorem shifted_board_symbols {A B : Fin n→Fin m→ℝ} {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ)
    (d : Cell n m→NetMember η ξ) (W : Finset ℤ) (o : Cell n m→ℝ) (h r : ℝ) (rp : 0<r)
    {κ : ℝ} (dist : ∀ i j,|A i j-B i j|≤κ) (a : Cell n m) :
    let enc := gridEncoder W o h r rp
    let P := symbolLaw enc (netOracle A ep xp d) a
    let Q := symbolLaw enc (netOracle B ep xp d) a
    TestBound P Q (ENNReal.ofReal (κ/(2*r))) ∧ TestBound Q P (ENNReal.ofReal (κ/(2*r))) := by
  dsimp only
  rw [←(gridEncoder_law W o h r rp (netOracle A ep xp d) a).map_eq,
      ←(gridEncoder_law W o h r rp (netOracle B ep xp d) a).map_eq,net_smoothing ep xp d a rp,net_smoothing ep xp d a rp]
  let μ := atomLaw (d a)
  letI : IsProbabilityMeasure μ := ((effective_noise_net ep xp).1 _ (d a).2).1
  have one {u v : ℝ} (bd : |u-v|≤κ) :
      TestBound (smoothedLaw μ (fun z => u+z) r) (smoothedLaw μ (fun z => v+z) r)
        (ENNReal.ofReal (κ/(2*r))) := by
    have mu : Measurable (fun z : ℝ => u+z) := measurable_const.add measurable_id
    have mv : Measurable (fun z : ℝ => v+z) := measurable_const.add measurable_id
    apply smoothed_test_bound mu mv _ rp _
    · simpa only [add_sub_add_right_eq_sub] using (integrable_const (μ:=μ) (|u-v|))
    · simpa only [add_sub_add_right_eq_sub,integral_const,measureReal_univ_eq_one,one_smul] using bd
  have bd := dist a.1 a.2
  exact ⟨push_test (one bd) (windowBin_m ..),push_test (one (by rwa [abs_sub_comm])) (windowBin_m ..)⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
