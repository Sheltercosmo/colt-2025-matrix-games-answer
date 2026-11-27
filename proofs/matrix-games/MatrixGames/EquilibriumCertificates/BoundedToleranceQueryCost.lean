import MatrixGames.EquilibriumCertificates.BoundedToleranceEnergy
import MatrixGames.EquilibriumCertificates.RandomBoardLearningComplexity

/-! # Pointwise query cost through the critical tolerance scale

One event on the realized board controls all positive tolerances up to a fixed
multiple of the inverse square root of the dimension. Confidence and noise
variance may also be chosen after the board is drawn.
-/

namespace GameUniqueness.EquilibriumCertificates

open ActualDeletion ActualSupport Filter MeasureTheory NearOptimalStrategy Real Residual
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

private theorem bounded_energy_charges {N : ℕ} {A : Fin N → Fin N → ℝ}
    {K ε : ℝ} (hK : 0 < K) (large : 4*K ≤ N) (he : 0 < ε)
    (x : StrictAnswer A ε) (η : ℝ) (bound : (N:ℝ)*energy x.p ≤ K) :
    (N:ℝ)^2/K ≤ (footprint x : ℝ) ∧
    η^2*N/(4*K*ε^2) ≤ (precision η x).toReal := by
  have hN : (0:ℝ) < N := by linarith
  have small : energy x.p ≤ 1/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    have := (le_div_iff₀ hN).mpr (show energy x.p * N ≤ K by linarith)
    have hKN : K/(N:ℝ) ≤ 1/4 := (div_le_iff₀ hN).mpr (by linarith)
    linarith
  have cap (i) : x.p i ≤ 1/2 := by
    have h : x.p i ^ 2 ≤ energy x.p :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x.p j)) (Finset.mem_univ i)
    nlinarith only [h.trans small, sq_nonneg (x.p i - 1/2)]
  obtain ⟨cells, charge⟩ := row_energy_certificate_bounds x η he (by norm_num) cap
  simp only [Fintype.card_fin] at cells
  constructor
  · apply (div_le_iff₀ hK).mpr
    have total := mul_le_mul_of_nonneg_right bound (show 0 ≤ (footprint x : ℝ) by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left cells hN.le, total]
  · apply (div_le_iff₀ (by positivity)).mpr
    have total := mul_le_mul_of_nonneg_right bound
      (mul_nonneg (sq_nonneg ε) (precision η x).toReal_nonneg)
    nlinarith only [mul_le_mul_of_nonneg_left charge hN.le, total]

/-- At any prescribed multiple B of the critical scale, the pointwise cost is
of order N² + v N log(1/δ)/ε². Its lower comparison constant depends only on
the entry law and B. The common exceptional event has exponentially small
probability and is uniform over the tolerance, confidence and noise proxy. -/
theorem bounded_tolerance_pointwise_complexity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b σ B : ℝ) (sym : MeasurePreserving (fun x : ℝ => 2*b-x) μ μ)
    (second : Integrable (fun x : ℝ => (x-b)^2) μ) (hs : 0<σ) (hB : 0<B)
    (var : (∫ x : ℝ, (x-b)^2 ∂μ) = σ^2) :
    ∃ K > 0, ∃ C > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      (law μ (n+1) (n+1)).real {z |
        let N := n+1
        ∃ ε δ : ℝ, ∃ v : ℝ≥0, 0<ε ∧ ε≤B/sqrt N ∧ 0<δ ∧ δ≤1/10 ∧ 0<v ∧
          let L := ENNReal.ofReal (log (1/δ))
          let cost := AdaptiveExperiment.pointwise (readBoard z) v ε δ
          ¬ (ENNReal.ofReal ((N:ℝ)^2/K) + L * ENNReal.ofReal ((v:ℝ)*N/(4*K*ε^2)) ≤
              ENNReal.ofReal AdaptiveExperiment.extractionConstant * cost ∧
             cost ≤ 24*(N*N:ℕ) + 27648*L*ENNReal.ofReal ((v:ℝ)*((N:ℝ)+N)/ε^2))} ≤
        C*exp (-c*(n+1)) := by
  let ν := CenteredGame.center μ b
  have shiftLaw : MeasurePreserving (fun x : ℝ => x-b) μ ν :=
    ⟨measurable_id.sub_const b,rfl⟩
  have refl : MeasurePreserving (fun x : ℝ => -x) ν ν := by
    refine ⟨measurable_neg,?_⟩
    rw [←shiftLaw.map_eq, Measure.map_map measurable_neg shiftLaw.measurable]
    calc
      _ = μ.map ((fun x : ℝ => x-b) ∘ (fun x : ℝ => 2*b-x)) := by
        congr 1; funext x; dsimp; ring
      _ = _ := by rw [←Measure.map_map shiftLaw.measurable sym.measurable, sym.map_eq]
  have meas : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  have second' := (shiftLaw.integrable_comp meas.aestronglyMeasurable).mp second
  have var' : (∫ x : ℝ, x^2 ∂ν) = σ^2 := by
    rw [←shiftLaw.map_eq, integral_map shiftLaw.measurable.aemeasurable meas.aestronglyMeasurable]
    exact var
  obtain ⟨K,hK,C,hC,c,hc,good⟩ :=
    bounded_tolerance_energy ν refl second' hs (mul_pos (by norm_num : (0:ℝ)<2) hB) var'
  refine ⟨K,hK,C,hC,c,hc,?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4*K)
  filter_upwards [good, eventually_ge_atTop n₀, eventually_ge_atTop (1:ℕ)] with n prob hn hn1
  let N := n+1
  letI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by dsimp [N]; omega)
  have large : 4*K ≤ (N:ℝ) :=
    hn₀.trans (by exact_mod_cast (show n₀ ≤ N by dsimp [N]; omega))
  let shift (z : Flat N N) := fun a => z a-b
  let bad := {z : Flat N N | ∃ w, near z (2*B/sqrt N) w ∧ K < (N:ℝ)*energy w}
  have boardLaw : MeasurePreserving shift (law μ N N) (law ν N N) :=
    measurePreserving_pi _ _ fun _ => shiftLaw
  have transfer : (law μ N N).real (shift ⁻¹' bad) ≤ (law ν N N).real bad := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [←boardLaw.map_eq]
    exact Measure.le_map_apply boardLaw.measurable.aemeasurable _
  apply le_trans _ (transfer.trans prob)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro z ⟨ε,δ,v,he,window,hd,small,hv,failure⟩
  by_contra safe
  apply failure
  refine ⟨le_trans ?_ (AdaptiveExperiment.pointwise_envelope_lower _ hv he hd small),
    rectangular_pointwise_upper (readBoard z) he hv hd small⟩
  apply le_iInf
  intro x
  let y := subtractAnswer b x
  have sec : near (shift z) (2*B/sqrt N) y.p := by
    apply near_mono (s := 2*ε)
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left window (by norm_num)
    · exact Or.inl (security_of_good (strict_good y he.le)).1
  have bound : (N:ℝ)*energy x.p ≤ K :=
    le_of_not_gt (fun h => safe ⟨y.p, sec, h⟩)
  obtain ⟨cells,charge⟩ := bounded_energy_charges hK large he x (sqrt v) bound
  refine add_le_add ?_ (mul_le_mul_left' ?_ _)
  · change ENNReal.ofReal ((N:ℝ)^2/K) ≤ (footprint x : ℝ≥0∞)
    exact (ENNReal.ofReal_le_ofReal cells).trans_eq (by simp)
  · calc
      ENNReal.ofReal ((v:ℝ)*N/(4*K*ε^2)) =
          ENNReal.ofReal ((sqrt (v:ℝ))^2*N/(4*K*ε^2)) :=
        congrArg (fun a : ℝ => ENNReal.ofReal (a*N/(4*K*ε^2)))
          (Real.sq_sqrt (show 0 ≤ (v:ℝ) from v.property)).symm
      _ ≤ _ := (ENNReal.ofReal_le_ofReal charge).trans ENNReal.ofReal_toReal_le

end
end GameUniqueness.EquilibriumCertificates
