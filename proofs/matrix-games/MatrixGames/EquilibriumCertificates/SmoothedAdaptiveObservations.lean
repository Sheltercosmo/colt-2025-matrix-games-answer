import MatrixGames.EquilibriumCertificates.AdaptiveExperimentStability
import MatrixGames.EquilibriumCertificates.UniformObservationSmoothing

/-! # Transport control of an adaptive transcript

For each queried cell couple the two original payoffs with mean absolute
error at most ξ. After adding independent uniform noise of radius r, the
probabilities of any finite-horizon history event differ by at most
Nξ/(2r), under the same adaptive rule and independently of its decisions.
-/

namespace GameUniqueness.EquilibriumCertificates.UniformSmoothing
open MeasureTheory Set AdaptiveExperiment
open scoped ENNReal NNReal
noncomputable section

theorem smoothed_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω→ℝ} (mx : Measurable X) {r : ℝ} (hr : 0<r) : IsProbabilityMeasure (smoothedLaw μ X r) := by
  letI := jitter_probability hr
  exact isProbabilityMeasure_map ((mx.comp measurable_fst).add measurable_snd).aemeasurable

theorem real_test_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ→ℝ≥0∞} (mf : Measurable f) (bound : ∀ x,f x≤1) :
    (∫⁻ z,f z ∂μ)=ENNReal.ofReal (∫ z,(f z).toReal ∂μ) := by
  have finite : (∫⁻ z,f z ∂μ)≠⊤ :=
    ne_top_of_le_ne_top (by simp : (∫⁻ _ : ℝ,(1:ℝ≥0∞) ∂μ)≠⊤) (lintegral_mono bound)
  rw [integral_toReal mf.aemeasurable (ae_of_all _ fun x => (bound x).trans_lt (by simp)),ENNReal.ofReal_toReal finite]

theorem smoothed_test_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω→ℝ} (mx : Measurable X) (my : Measurable Y) (dist : Integrable (fun w => |X w-Y w|) μ)
    {r ξ : ℝ} (hr : 0<r) (budget : (∫ w,|X w-Y w| ∂μ) ≤ ξ) :
    TestBound (smoothedLaw μ X r) (smoothedLaw μ Y r) (ENNReal.ofReal (ξ/(2*r))) := by
  letI := smoothed_probability (μ:=μ) mx hr
  letI := smoothed_probability (μ:=μ) my hr
  intro f mf bound
  let g (x : ℝ) := (f x).toReal
  have mg : Measurable g := mf.ennreal_toReal
  have bg (x : ℝ) : g x∈Icc 0 1 := by
    exact ⟨ENNReal.toReal_nonneg,by simpa [g] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) (bound x)⟩
  have h := (le_abs_self _).trans (smoothed_test_distance mx my dist hr mg bg)
  have le := h.trans (div_le_div_of_nonneg_right budget (by positivity))
  have p : 0≤∫ z,g z ∂smoothedLaw μ Y r := integral_nonneg fun x => (bg x).1
  rw [real_test_integral mf bound,real_test_integral mf bound,←ENNReal.ofReal_add p
    (div_nonneg ((integral_nonneg fun _ => abs_nonneg _).trans budget) (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  change (∫ z,g z ∂smoothedLaw μ X r) ≤ (∫ z,g z ∂smoothedLaw μ Y r)+ξ/(2*r)
  linarith

theorem smoothed_transcript {n m : ℕ} {A B : Fin n→Fin m→ℝ} {c c' : ℝ≥0}
    (P : Rule n m) (E : CellLaws A c) (F : CellLaws B c') (N : ℕ)
    (μ : Cell n m→Measure (ℝ×ℝ)) (prob : ∀ u,IsProbabilityMeasure (μ u))
    {r ξ : ℝ} (hr : 0<r)
    (left : ∀ u,E.marginal u=smoothedLaw (μ u) Prod.fst r)
    (right : ∀ u,F.marginal u=smoothedLaw (μ u) Prod.snd r)
    (dist : ∀ u,Integrable (fun w : ℝ×ℝ => |w.1-w.2|) (μ u))
    (budget : ∀ u,(∫ w : ℝ×ℝ,|w.1-w.2| ∂μ u)≤ξ)
    {S : Set Past} (ms : MeasurableSet S) :
    (law E) ((fun w => atStage P w N) ⁻¹' S) ≤ (law F) ((fun w => atStage P w N) ⁻¹' S)+N*ENNReal.ofReal (ξ/(2*r)) := by
  apply adaptive_event_bound P E F _ N ms
  intro u
  rw [left,right]
  letI := prob u
  exact smoothed_test_bound measurable_fst measurable_snd (dist u) hr (budget u)

end
end GameUniqueness.EquilibriumCertificates.UniformSmoothing
