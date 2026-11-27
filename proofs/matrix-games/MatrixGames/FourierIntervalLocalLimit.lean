import MatrixGames.TranslatedProjectionWindows
import MatrixGames.FejerComparison

/-! A local limit principle with an arbitrary reference probability having
integrable characteristic function. Uniformity includes moving interval
centers and the comparison is on the inverse square-root spatial scale. -/
namespace GameUniqueness.LocalLimit
open MeasureTheory Filter FejerSmoothing BandScaling
open scoped Topology

theorem interval_of_band (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (γ : Measure ℝ) [IsProbabilityMeasure γ] (hg : Integrable (charFun γ))
    (N : ℕ → ℕ) (hpos : ∀ n, 0 < N n)
    (band : ∀ T > 0, Tendsto (fun n => ∫ u : ℝ,
      ‖FourierLimit.cut T (N n) (charFun (ν n)) u-charFun γ u‖) atTop (𝓝 0))
    (a b : ℝ) (hab : a ≤ b) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : ℝ, Real.sqrt (N n)*
      |intervalMass (dilate (Real.sqrt (N n)) (ν n)) a b z -
       intervalMass (dilate (Real.sqrt (N n)) γ) a b z| ≤ ε := by
  let r (n : ℕ) := Real.sqrt (N n)
  have hr (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (by exact_mod_cast hpos n)
  obtain ⟨⟨C,hC,coarse⟩,fine⟩ := LocalWindows.coarse_fine ν γ N hg band a b
  apply interval_comparison _ _ a b r hr C hC coarse fine
  intro k η hη
  let T : ℝ := (k+1 : ℕ)
  have hT : 0 < T := by dsimp [T]; positivity
  let A := (b-a)/baseMass
  have h := (local_band_difference ν γ hg N T hT.le (band T hT)).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hη] with n hn
  intro z
  have he := FejerComparison.smoothedMass_difference k (dilate (r n) (ν n)) (dilate (r n) γ) hab z
  apply (mul_le_mul_of_nonneg_left he (hr n).le).trans
  apply le_trans _ hn.le
  exact (mul_left_comm _ _ _).le

end GameUniqueness.LocalLimit
