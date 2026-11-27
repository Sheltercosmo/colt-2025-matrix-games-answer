import MatrixGames.ProjectionFourierConvergence
import MatrixGames.FourierSmallBall

/-! A qualitative local limit at a singleton. Cutoff is chosen first, and
the resulting estimate holds simultaneously for every possible atom. -/
namespace GameUniqueness.Projection
open MeasureTheory Filter Set
open scoped Topology

theorem band_mass (ν : Measure ℝ) [IsProbabilityMeasure ν] (T : ℝ) (n : ℕ)
    (g : ℝ → ℂ) (hg : Integrable g) :
    (∫ u in Icc (-(T*Real.sqrt n)) (T*Real.sqrt n), ‖charFun ν u‖) ≤
      (∫ u, ‖FourierLimit.cut T n (charFun ν) u-g u‖) + ∫ u, ‖g u‖ := by
  let D := Icc (-(T*Real.sqrt n)) (T*Real.sqrt n)
  let f := FourierLimit.cut T n (charFun ν)
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) D := integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Icc).mpr
    (hc.mono' measurable_charFun.aestronglyMeasurable (.of_forall fun u => norm_charFun_le_one u))
  calc
    _ = ∫ u, ‖f u‖ := by simp only [f,FourierLimit.cut,norm_indicator_eq_indicator_norm,
                                      integral_indicator measurableSet_Icc]
    _ ≤ ∫ u, ‖f u-g u‖ + ‖g u‖ := integral_mono hf.norm ((hf.sub hg).norm.add hg.norm)
      (fun u => by simpa using norm_add_le (f u-g u) (g u))
    _ = _ := integral_add (hf.sub hg).norm hg.norm

/-- An expanding-band L¹ local limit forces uniformly vanishing singletons
on the local scale. The statement has the order of quantifiers of a supremum. -/
theorem atom_small_of_band_L1 (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (N : ℕ → ℕ) (hpos : ∀ n, 0 < N n) (g : ℝ → ℂ) (hg : Integrable g)
    (band : ∀ T > 0, Tendsto (fun n => ∫ u : ℝ, ‖FourierLimit.cut T (N n) (charFun (ν n)) u-g u‖)
      atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : ℝ, Real.sqrt (N n)*(ν n).real {z} < ε := by
  intro ε hε
  let M := (∫ u, ‖g u‖) + 1
  have hM : 0 < M := by
    dsimp [M]; linarith [show 0 ≤ (∫ u : ℝ, ‖g u‖) from integral_nonneg (fun u => norm_nonneg (g u))]
  let T := 2*M/ε
  have hT : 0 < T := by dsimp [T]; positivity
  have hTε : ε*T = 2*M := by dsimp [T]; field_simp
  filter_upwards [(band T hT).eventually_lt_const zero_lt_one] with n h
  intro z
  have hs : 0 < Real.sqrt (N n) := Real.sqrt_pos.mpr (by exact_mod_cast hpos n)
  have hh := (le_div_iff₀ (mul_pos hT hs)).mp
    (FourierSmallBall.singleton_le_band (ν n) (mul_pos hT hs) z)
  have hb := band_mass (ν n) T (N n) g hg
  apply (lt_of_mul_lt_mul_right (a := T) _ hT.le)
  rw [hTε]
  dsimp [M] at *
  nlinarith only [hh,hb,h,hM]

/-- For actual iid projections with unit directions converging to half-normal
shape, sqrt(N) times the largest exact point probability tends to zero. -/
theorem halfNormal_projection_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (Vpos : 0 < ∫ x : ℝ, x^2 ∂μ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hpos : ∀ n, 0 < N n)
    (v : (n : ℕ) → Fin (N n) → ℝ) (unit : ∀ n, ∑ j, (v n j)^2 = 1)
    (P : (n : ℕ) → Measure (Fin (N n) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n : ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = ProbabilityTheory.gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ w, |Real.sqrt (N n)*v n w.1-Real.sqrt 2*max w.2 0| ∂P n)
      atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : ℝ, Real.sqrt (N n)*
      (WeightedChar.projectionLaw μ (v n)).real {z} < ε := by
  letI (n : ℕ) : IsProbabilityMeasure (WeightedChar.projectionLaw μ (v n)) := by
    unfold WeightedChar.projectionLaw
    apply isProbabilityMeasure_map
    apply Measurable.aemeasurable; fun_prop
  let V := ∫ x : ℝ, x^2 ∂μ
  have igR : Integrable (fun u : ℝ => Real.exp (-(u^2/2)*V)) := by
    convert integrable_exp_neg_mul_sq (half_pos Vpos) using 2 with u
    congr 1; ring
  exact atom_small_of_band_L1 _ N hpos _ igR.ofReal
    (gaussian_band_L1 μ sym h₂ Vpos N hN hpos v unit P idx gauss cost)

end GameUniqueness.Projection
