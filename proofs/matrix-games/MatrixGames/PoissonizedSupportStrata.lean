import MatrixGames.MarkedOptimalSupport
import MatrixGames.MarkedSupportPoissonization

/-! Exact changes of law between the square-core stratum of an actual iid
atomless board, its Poisson mixture, and the fixed-dimensional board. -/
namespace GameUniqueness.PoissonBridge
open Set MeasureTheory ProbabilityTheory ActualSupport Poissonization Selector
open scoped ENNReal NNReal

noncomputable def cellProbability (μ : Measure ℝ) (k u v : ℕ) (D : Set Mark) : ℝ≥0∞ :=
  (Measure.pi fun _ : (Fin k ⊕ Fin u) × (Fin k ⊕ Fin v) => μ)
    {b | mark μ (readBoard b) ∈ D ∧ K (readBoard b) = k ∧ colK (readBoard b) = k}

private theorem extension_coe (k u : ℕ) (F : ℝ≥0) :
    ENNReal.ofReal (extensionWeight k u F) = ((k+u).choose k:ℝ≥0∞)*(F:ℝ≥0∞)^u := by
  simp [extensionWeight,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_pow F.coe_nonneg]

/-- The dimension-conditioned stratum is identified from the actual board
law, with no assumption about independence between marks and support size. -/
theorem game_cell (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (k u v : ℕ) (hk : 0<k) (D : Set Mark) (hD : MeasurableSet D) (r s : ℝ≥0) :
    poissonPMF r (k+u)*poissonPMF s (k+v)*cellProbability μ k u v D =
      ∫⁻ A in markedCore μ D,
        cellWeight r s (mark μ A).1 (mark μ A).2.1 k u v ∂iid μ (Fin k) (Fin k) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have H := iid_marked_support_formula (R := Fin k) (C := Fin k) (U := Fin u) (V := Fin v)
    μ D hD rfl
  simp only [Fintype.card_fin,Fintype.card_sum] at H
  unfold cellProbability
  rw [H]
  let d := poissonPMF r (k+u)*poissonPMF s (k+v)*((k+u).choose k)*((k+v).choose k)
  have hd : d≠∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _)
  rw [show ∀ a b c e : ℝ≥0∞, a*(b*c*e) = (a*b*c)*e by intros; ac_rfl,
    ←lintegral_const_mul' d _ hd]
  apply lintegral_congr
  intro A
  dsimp only [d]
  unfold cellWeight
  have nonneg (a : ℕ) (f : ℝ≥0) : 0 ≤ extensionWeight k a f := by unfold extensionWeight; positivity
  simp only [ENNReal.ofReal_mul (mul_nonneg poissonPMFReal_nonneg (nonneg _ _)),
    ENNReal.ofReal_mul poissonPMFReal_nonneg,extension_coe,mark]
  change _ = ((poissonPMF r (k+u) * _) * (poissonPMF s (k+v) * _))
  ac_rfl

/-- The Poissonized mass of a Borel set of *actual* marks on support k.
Summing over all unused rows and columns exactly marginalizes the two
residual Poisson laws. The dimension prior is untruncated. -/
theorem game_marginal (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (k : ℕ) (hk : 0<k) (D : Set Mark) (hD : MeasurableSet D) (r s : ℝ≥0) :
    ∑' u : ℕ, ∑' v : ℕ, poissonPMF r (k+u)*poissonPMF s (k+v)*cellProbability μ k u v D =
      ∫⁻ A in markedCore μ D, markMass r s (mark μ A).1 (mark μ A).2.1 k ∂iid μ (Fin k) (Fin k) := by
  simp_rw [game_cell μ k _ _ hk D hD]
  exact marked_marginal _ _ _ _ (mark_measurable μ).fst (mark_measurable μ).snd.fst _

/-- The reverse change of measure for a specified square dimension. The
denominator is the actual product of the two marginal dimension masses. -/
theorem fixed_square_cell (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (k u : ℕ) (hk : 0<k) (D : Set Mark) (hD : MeasurableSet D) (r : ℝ≥0) (hr : 0<r) :
    cellProbability μ k u u D =
      (∫⁻ A in markedCore μ D, markMass r r (mark μ A).1 (mark μ A).2.1 k *
        poissonPMF (r*(mark μ A).1) u * poissonPMF (r*(mark μ A).2.1) u ∂iid μ (Fin k) (Fin k)) /
      (poissonPMF r (k+u))^2 := by
  have H := game_cell μ k u u hk D hD r r
  simp_rw [cellWeight_factor] at H
  rw [←H,pow_two,mul_comm (_*_) (cellProbability ..),ENNReal.mul_div_cancel_right]
  · exact mul_ne_zero (ENNReal.ofReal_pos.mpr (poissonPMFReal_pos hr)).ne'
      (ENNReal.ofReal_pos.mpr (poissonPMFReal_pos hr)).ne'
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

end GameUniqueness.PoissonBridge
