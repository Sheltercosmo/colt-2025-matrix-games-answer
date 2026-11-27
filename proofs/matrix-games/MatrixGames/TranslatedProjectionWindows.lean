import MatrixGames.FourierBandScaling
import MatrixGames.FejerSmoothing

/-! Uniform translated-window bounds for the unnormalized projections and
the dilated reference distribution. -/
open MeasureTheory Filter Set
open scoped Topology
namespace GameUniqueness.LocalWindows
open BandScaling FourierSmallBall FejerSmoothing

noncomputable def scale (N : ℕ → ℕ) (n : ℕ) : ℝ := Real.sqrt (N n)

noncomputable def enlarged (N : ℕ → ℕ) (ν : ℕ → Measure ℝ) (n : ℕ) : Measure ℝ :=
  dilate (scale N n) (ν n)

instance (N : ℕ → ℕ) (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] (n : ℕ) :
    IsProbabilityMeasure (enlarged N ν n) := by unfold enlarged; infer_instance

noncomputable def massBound (γ : Measure ℝ) : ℝ := 1 + ∫ u : ℝ, ‖charFun γ u‖

theorem massBound_pos (γ : Measure ℝ) : 0 < massBound γ := by
  unfold massBound
  linarith only [show 0 ≤ ∫ u : ℝ, ‖charFun γ u‖ from integral_nonneg (fun _ => norm_nonneg _)]

private theorem ball_of_band (ν : Measure ℝ) [IsProbabilityMeasure ν] {T r B : ℝ}
    (hT : 0 < T) (hr : 0 ≤ r) (hb : (∫ u in Icc (-(T*r)) (T*r), ‖charFun ν u‖) ≤ B) (z : ℝ) :
    r*(dilate r ν).real {x : ℝ | |x-z| ≤ 1/T} ≤ 4*B/T := by
  have h := mul_le_mul_of_nonneg_left (interval_le_band (dilate r ν) hT z) hr
  simp only [char_dilate] at h
  refine h.trans ?_
  rw [show r*(4*(∫ u in Icc (-T) T, ‖charFun ν (r*u)‖)/T) =
      4*(r*(∫ u in Icc (-T) T, ‖charFun ν (r*u)‖))/T by ring,
      scale_Icc (fun u => ‖charFun ν u‖) T r hT.le hr]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hT.le

/-- On each fixed radius the eventual bound is uniform over the center and
linear in the radius, with the same constant for both distributions. -/
theorem scaled_small_ball (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (γ : Measure ℝ) [IsProbabilityMeasure γ] (N : ℕ → ℕ) (hg : Integrable (charFun γ))
    (band : ∀ T > 0, Tendsto (fun n => ∫ u : ℝ,
      ‖FourierLimit.cut T (N n) (charFun (ν n)) u-charFun γ u‖) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z : ℝ, scale N n*(enlarged N ν n).real {x : ℝ | |x-z| ≤ δ} ≤ 4*massBound γ*δ ∧
      scale N n*(dilate (scale N n) γ).real {x : ℝ | |x-z| ≤ δ} ≤ 4*massBound γ*δ := by
  let T : ℝ := 1/δ
  have hT : 0 < T := by dsimp [T]; positivity
  have hrec : 1/T = δ := by simp [T]
  filter_upwards [(band T hT).eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn
  have hr : 0 ≤ scale N n := Real.sqrt_nonneg _
  have h₁ : (∫ u in Icc (-(T*scale N n)) (T*scale N n), ‖charFun (ν n) u‖) ≤ massBound γ :=
    (Projection.band_mass (ν n) T (N n) (charFun γ) hg).trans (add_le_add_right hn.le _)
  have h₂ : (∫ u in Icc (-(T*scale N n)) (T*scale N n), ‖charFun γ u‖) ≤ massBound γ :=
    (setIntegral_le_integral hg.norm (.of_forall fun _ => norm_nonneg _)).trans (by
      unfold massBound; linarith)
  intro z
  simpa only [enlarged,hrec,div_eq_mul_inv,show T⁻¹ = δ by simpa only [one_div] using hrec] using
    And.intro (ball_of_band (ν n) hT hr h₁ z) (ball_of_band γ hT hr h₂ z)

private theorem interval_in_ball (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b z : ℝ) :
    intervalMass μ a b z ≤ μ.real {x : ℝ | |x-(z+a)| ≤ |b-a|+1} := by
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  change z+a ≤ x ∧ x ≤ z+b at hx
  change |x-(z+a)| ≤ |b-a|+1
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  linarith only [hx.2,le_abs_self (b-a)]

/-- Coarse and fine inputs of the interval smoothing theorem, deduced solely
from integrability of the reference characteristic function and cutoff L¹ convergence. -/
theorem coarse_fine (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (γ : Measure ℝ) [IsProbabilityMeasure γ] (N : ℕ → ℕ) (hg : Integrable (charFun γ))
    (band : ∀ T > 0, Tendsto (fun n => ∫ u : ℝ,
      ‖FourierLimit.cut T (N n) (charFun (ν n)) u-charFun γ u‖) atTop (𝓝 0))
    (a b : ℝ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ z : ℝ,
      scale N n * intervalMass (enlarged N ν n) a b z ≤ C ∧
      scale N n * intervalMass (dilate (scale N n) γ) a b z ≤ C) ∧
    (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : ℝ,
      scale N n*(enlarged N ν n).real {x : ℝ | |x-z| ≤ δ} ≤ η ∧
      scale N n*(dilate (scale N n) γ).real {x : ℝ | |x-z| ≤ δ} ≤ η) := by
  have hb := massBound_pos γ
  constructor
  · let w := |b-a|+1
    have hw : 0 < w := by dsimp [w]; positivity
    refine ⟨4*massBound γ*w,by positivity,?_⟩
    filter_upwards [scaled_small_ball ν γ N hg band w hw] with n H
    intro z
    have hr : 0 ≤ scale N n := Real.sqrt_nonneg _
    exact ⟨(mul_le_mul_of_nonneg_left (interval_in_ball _ a b z) hr).trans (H (z+a)).1,
      (mul_le_mul_of_nonneg_left (interval_in_ball _ a b z) hr).trans (H (z+a)).2⟩
  · intro η hη
    let δ := η / (4*massBound γ)
    have hd : 0 < δ := by dsimp [δ]; positivity
    refine ⟨δ,hd,?_⟩
    have he : 4*massBound γ*δ = η := by dsimp [δ]; field_simp
    simpa only [he] using scaled_small_ball ν γ N hg band δ hd

end GameUniqueness.LocalWindows
