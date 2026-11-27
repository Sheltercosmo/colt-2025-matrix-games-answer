import MatrixGames.IntegratedFourierConvergence
import MatrixGames.LowFrequencyDamping
import MatrixGames.WeightedCharacteristicFunctions
import MatrixGames.InfinitesimalStrategyCoordinates
import Mathlib.MeasureTheory.Integral.Pi

/-! The weighted product in the frequency estimates is the characteristic
function of the independent new row tested against the chosen coefficients. -/
namespace GameUniqueness.Projection
open MeasureTheory Filter
open scoped BigOperators Topology

open WeightedChar

/-- Gaussian L¹ approximation of the actual projection characteristic function
on every frequency window of fixed width before normalization. -/
theorem gaussian_band_L1 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (Vpos : 0 < ∫ x : ℝ, x^2 ∂μ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hpos : ∀ n, 0 < N n)
    (v : (n : ℕ) → Fin (N n) → ℝ) (unit : ∀ n, ∑ j, (v n j)^2 = 1)
    (P : (n : ℕ) → Measure (Fin (N n) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n : ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = ProbabilityTheory.gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ w, |Real.sqrt (N n)*v n w.1-Real.sqrt 2*max w.2 0| ∂P n)
      atTop (𝓝 0))
    (T : ℝ) (hT : 0 < T) :
    Tendsto (fun n => ∫ u : ℝ, ‖FourierLimit.cut T (N n) (charFun (projectionLaw μ (v n))) u -
      ((Real.exp (-(u^2/2)*(∫ x : ℝ, x^2 ∂μ)) : ℝ):ℂ)‖) atTop (𝓝 0) := by
  let V := ∫ x : ℝ, x^2 ∂μ
  obtain ⟨d,hd,small⟩ := DirectionCoupling.infinitesimal_from_couplings N hN hpos v unit P idx gauss cost
  let b (n : ℕ) (j : Fin (N n)) := Real.sqrt (N n)*v n j
  have nt := LowFrequency.nontriv_of_second_pos μ Vpos
  obtain ⟨η₀,hη₀,r,hr,A,hA,Hlow⟩ := LowFrequency.halfNormal_low_band μ sym nt
  obtain ⟨η,hη,c,hc,Hmid⟩ := MiddleFrequency.halfNormal_middle_band μ sym nt r T hr hT
  have igR : Integrable (fun u : ℝ => Real.exp (-(u^2/2)*V)) := by
    convert integrable_exp_neg_mul_sq (half_pos Vpos) using 2 with u
    congr 1; ring
  have igC : Integrable (fun u : ℝ => ((Real.exp (-(u^2/2)*V) : ℝ):ℂ)) := igR.ofReal
  have hs (n) : 0 < Real.sqrt (N n) := Real.sqrt_pos.mpr (by exact_mod_cast hpos n)
  have arg (n) (u : ℝ) (j) : (u/Real.sqrt (N n))*b n j = u*v n j := by
    dsimp [b]; field_simp [(hs n).ne']; ring
  refine FourierLimit.expanding_band_L1 N hN _ _ ?_ igC
    (projection_charFun_tendsto μ sym h₂ v unit d hd small) r T A c hT hA hc ?_ ?_
  · intro n
    rw [funext (projection_charFun μ (v n))]
    exact Finset.measurable_prod Finset.univ (fun j _ =>
      measurable_charFun.comp (measurable_id.mul_const (v n j)))
  · filter_upwards [cost.eventually_lt_const hη₀] with n hcost
    intro u hu
    have harg : |u/Real.sqrt (N n)| ≤ r := by
      rw [abs_div,abs_of_pos (hs n)]; exact (div_le_iff₀ (hs n)).mpr hu
    have H := Hlow (hpos n) (b n) (P n) (idx n) (gauss n) hcost.le _ harg
    simp only [arg, ← projection_charFun] at H
    apply H.trans_eq
    congr 1
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg (N n))]
    field_simp [show (N n:ℝ) ≠ 0 by exact_mod_cast (hpos n).ne']; ring
  · filter_upwards [cost.eventually_lt_const hη] with n hcost
    intro u hl hu
    have harg₁ : r ≤ |u/Real.sqrt (N n)| := by
      rw [abs_div,abs_of_pos (hs n)]; exact (le_div_iff₀ (hs n)).mpr hl
    have harg₂ : |u/Real.sqrt (N n)| ≤ T := by
      rw [abs_div,abs_of_pos (hs n)]; exact (div_le_iff₀ (hs n)).mpr hu
    simpa only [arg,projection_charFun] using Hmid (hpos n) (b n) (P n) (idx n) (gauss n)
      hcost.le _ harg₁ harg₂

end GameUniqueness.Projection
