import MatrixGames.WeightedCharacteristicFunctions
import MatrixGames.SymmetricEndpointMoments
import MatrixGames.FourierSmallBall
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Field.Power

/-! A direct one-dimensional Bernoulli Fourier estimate in terms of distance
of the line of frequencies from the integer lattice. -/
namespace GameUniqueness.FairLatticeAnticoncentration
open Set Real MeasureTheory ProbabilityTheory SymmetricEndpoint WeightedChar
open scoped BigOperators ENNReal

noncomputable def latticeEnergy {I : Type*} [Fintype I] (w : I → ℝ) (θ : ℝ) : ℝ :=
  ∑ i, (θ*w i - (round (θ*w i):ℝ))^2

/-- No frequency up to D violates the relative-and-absolute lattice-distance
threshold. This quantifier form avoids endpoint conventions for the LCD. -/
def avoids {I : Type*} [Fintype I] (w : I → ℝ) (γ α D : ℝ) : Prop :=
  ∀ θ : ℝ, |θ|≤D → min ((γ*θ)^2) (α^2) ≤ latticeEnergy w θ

private theorem cosine (u : ℝ) : |cos (π*u)| ≤ exp (-2*(u-(round u:ℝ))^2) := by
  let b := u-(round u:ℝ)
  have hb : |b|≤1/2 := abs_sub_round u
  have half : |π*b|≤π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hb pi_pos.le]
  have h := Real.cos_le_one_sub_mul_cos_sq (x:=π*b) (half.trans (by linarith [pi_pos]))
  have hn := cos_nonneg_of_mem_Icc (show π*b ∈ Icc (-(π/2)) (π/2) from abs_le.mp half)
  have idn : |cos (π*u)|=cos (π*b) := by
    rw [show π*u=π*b+(round u:ℝ)*π by dsimp [b]; ring,cos_add_int_mul_pi,abs_mul,abs_of_nonneg hn]
    rcases Int.even_or_odd (round u) with e|e
    · simp [e.neg_one_zpow]
    · simp [e.neg_one_zpow]
  rw [idn]
  have f : 2/π^2*(π*b)^2=2*b^2 := by field_simp; ring
  rw [f] at h
  exact h.trans (by linarith only [Real.add_one_le_exp (-2*b^2)])

private theorem fair_char (t : ℝ) : charFun fairSigns t=(cos t:ℂ) := by
  rw [WeightedChar.charFun_eq_cos fairSigns fairSigns_symmetric]
  congr 1
  unfold fairSigns
  have hi (x : ℝ) : Integrable (fun x : ℝ => cos (t*x)) ((2:ℝ≥0∞)⁻¹ • Measure.dirac x) :=
    (integrable_dirac (a:=x)).smul_measure (by norm_num)
  rw [integral_add_measure (hi 1) (hi (-1)),integral_smul_measure,integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num
  ring

theorem char_bound {I : Type*} [Fintype I] (w : I → ℝ) (t : ℝ) :
    ‖charFun (projectionLaw fairSigns w) t‖ ≤ exp (-2*latticeEnergy w (t/π)) := by
  rw [projection_charFun, norm_prod]
  simp_rw [fair_char,Complex.norm_real,Real.norm_eq_abs]
  have b (i : I) := cosine (t/π*w i)
  have m (i : I) : π*(t/π*w i)=t*w i := by field_simp
  simp_rw [m] at b
  apply (Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => b i)).trans_eq
  rw [←Real.exp_sum,latticeEnergy,Finset.mul_sum]

theorem interval_bound {I : Type*} [Fintype I] (w : I → ℝ) {γ α D T : ℝ}
    (hγ : 0<γ) (hT : 0<T) (ht : T≤π*D) (sep : avoids w γ α D) (z : ℝ) :
    (projectionLaw fairSigns w).real {x | |x-z|≤1/T} ≤
      4*sqrt (π/(2*(γ/π)^2))/T+8*exp (-2*α^2) := by
  let ν := projectionLaw fairSigns w
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map (by apply Measurable.aemeasurable; fun_prop)
  let b := 2*(γ/π)^2
  have hb : 0<b := by dsimp [b]; positivity
  let S := Icc (-T) T
  have tnn : 0≤T := hT.le
  have att (t : ℝ) (h : t∈S) : ‖charFun ν t‖ ≤ exp (-b*t^2)+exp (-2*α^2) := by
    have freq : |t/π|≤D := by
      rw [abs_div,abs_of_pos pi_pos]
      exact (div_le_iff₀ pi_pos).mpr ((abs_le.mpr h).trans (by linarith only [ht]))
    have low := sep _ freq
    have base := char_bound w t
    have ee : -2*(γ*(t/π))^2= -b*t^2 := by dsimp [b]; ring
    rcases le_total ((γ*(t/π))^2) (α^2) with le|le
    · rw [min_eq_left le] at low
      exact base.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left low (by norm_num : (-2:ℝ)≤0))).trans
        (by rw [ee]; linarith only [Real.exp_pos (-2*α^2)]))
    · rw [min_eq_right le] at low
      exact base.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left low (by norm_num : (-2:ℝ)≤0))).trans
        (le_add_of_nonneg_left (exp_pos _).le))
  have fi := integrable_exp_neg_mul_sq hb
  haveI : IsFiniteMeasure (volume.restrict S) := by dsimp [S]; infer_instance
  have ci : IntegrableOn (fun t : ℝ => ‖charFun ν t‖) S :=
    (integrable_const (μ:=volume.restrict S) (1:ℝ)).mono'
      stronglyMeasurable_charFun.norm.aestronglyMeasurable
      (.of_forall fun t => by simpa only [Real.norm_eq_abs,abs_norm] using norm_charFun_le_one (μ:=ν) t)
  have ints := setIntegral_mono_on ci (fi.integrableOn.add (integrable_const (μ:=volume.restrict S) _)) measurableSet_Icc att
  simp only [Pi.add_apply] at ints
  rw [integral_add fi.integrableOn (integrable_const (μ:=volume.restrict S) _),integral_const] at ints
  have mass : (volume.restrict S).real univ=2*T := by
    simp [S,measureReal_restrict_apply_univ,Real.volume_real_Icc_of_le (by linarith : -T≤T)]; ring
  rw [mass,smul_eq_mul] at ints
  have ii := setIntegral_le_integral (s:=S) fi (.of_forall fun t => (exp_pos _).le)
  rw [integral_gaussian] at ii
  have H := FourierSmallBall.interval_le_band ν hT z
  apply H.trans
  apply (div_le_iff₀ hT).mpr
  have eqn : (4*sqrt (π/b)/T+8*exp (-2*α^2))*T=4*sqrt (π/b)+8*exp (-2*α^2)*T := by rw [add_mul,div_mul_cancel₀ _ hT.ne']
  rw [←show b=2*(γ/π)^2 from rfl,eqn]
  linarith only [ints,ii]

end GameUniqueness.FairLatticeAnticoncentration
