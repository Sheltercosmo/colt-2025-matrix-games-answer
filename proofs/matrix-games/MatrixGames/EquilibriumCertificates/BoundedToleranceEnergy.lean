import NearOptimalStrategyRigidity

/-! # Energy at a bounded multiple of the critical security tolerance

Mixing a strategy with an exact optimizer of the same player contracts its
security loss linearly. Since the weights are nonnegative, its contribution
to the energy of the mixture is at least the square of its mixing weight.
-/

namespace GameUniqueness.EquilibriumCertificates

open ActualDeletion ActualSupport Filter MeasureTheory NearOptimalStrategy Real Residual
open scoped BigOperators Topology

/-- A strategy with one-sided loss at most s can be contracted towards an
optimal strategy. The new loss is at most t*s and its energy is at least
t² times the old energy. This holds on each individual, nonempty board. -/
theorem mix_optimum_security_energy {n : ℕ} [NeZero n] {z : Flat n n}
    {w : Fin n → ℝ} {s t : ℝ} (hw : near z s w) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ u, near z (t*s) u ∧ t^2 * energy w ≤ energy u := by
  let mix (v : Fin n → ℝ) := fun i => t*w i + (1-t)*v i
  have hw' : IsStrategy w := hw.elim (fun h => h.1) (fun h => h.1)
  have hc : 0 ≤ 1-t := sub_nonneg.mpr h1
  have strat (v) (hv : IsStrategy v) : IsStrategy (mix v) := by
    constructor
    · exact fun i => add_nonneg (mul_nonneg ht (hw'.1 i)) (mul_nonneg hc (hv.1 i))
    · simp [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hw'.2, hv.2]
  have bound (v) (hv : IsStrategy v) : t^2 * energy w ≤ energy (mix v) := by
    simp only [energy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg ht (hw'.1 i))
      (le_add_of_nonneg_right (mul_nonneg hc (hv.1 i))) 2
  have dot (v a : Fin n → ℝ) :
      ∑ i, mix v i * a i = t * (∑ i, w i * a i) + (1-t) * ∑ i, v i * a i := by
    simp [mix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  obtain ⟨row,col⟩ := Selector.optimal (readBoard z)
  rcases hw with left | right
  · refine ⟨mix (Selector.p (readBoard z)), Or.inl ⟨strat _ row.1, ?_⟩, bound _ row.1⟩
    intro j
    change _ ≤ ∑ i, mix _ i * readBoard z i j
    rw [dot]
    change _ ≤ t*colPay _ w j + (1-t)*colPay _ _ j
    nlinarith only [mul_le_mul_of_nonneg_left (left.2 j) ht,
      mul_le_mul_of_nonneg_left (row.2 j) hc]
  · refine ⟨mix (Selector.q (readBoard z)), Or.inr ⟨strat _ col.1, ?_⟩, bound _ col.1⟩
    intro i
    change ∑ j, readBoard z i j * mix _ j ≤ _
    simp_rw [mul_comm (readBoard z i _) (mix _ _)]
    rw [dot]
    simp_rw [mul_comm (w _) (readBoard z i _), mul_comm (Selector.q _ _) (readBoard z i _)]
    change t*rowPay _ w i + (1-t)*rowPay _ _ i ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left (right.2 i) ht,
      mul_le_mul_of_nonneg_left (col.2 i) hc]

/-- For any fixed B > 0, uniformly over both players and all strategies with
security loss at most B/√n, n times the energy is bounded by a constant
depending only on B and the centered symmetric entry law. The exceptional
probability decays exponentially for all sufficiently large n. -/
theorem bounded_tolerance_energy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B)
    (var : (∫ x : ℝ, x^2 ∂μ) = σ^2) :
    ∃ K > 0, ∃ C > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      (law μ (n+1) (n+1)).real
        {z | ∃ w, near z (B / sqrt (n+1:ℕ)) w ∧ K < (n+1:ℕ)*energy w}
        ≤ C*exp (-c*(n+1)) := by
  obtain ⟨b,hb,C,hC,c,hc,small⟩ := energy_concentration μ sym h₂ σ hσ var 1 zero_lt_one
  let t := min 1 (b/B)
  have ht : 0 < t := lt_min zero_lt_one (div_pos hb hB)
  have htB : t*B ≤ b := (le_div_iff₀ hB).mp (min_le_right _ _)
  have ht2 : 0 < t^2 := sq_pos_of_pos ht
  refine ⟨(π+1)/t^2, div_pos (by positivity) ht2, C,hC,c,hc,?_⟩
  filter_upwards [small] with n hn
  refine le_trans (measureReal_mono (μ := law μ (n+1) (n+1)) ?_) hn
  rintro z ⟨w,hw,large⟩
  obtain ⟨u,hu,huE⟩ := mix_optimum_security_energy hw ht.le (min_le_left _ _)
  have level : t * (B / sqrt (n+1:ℕ)) ≤ b / sqrt (n+1:ℕ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right htB (sqrt_nonneg _)
  refine ⟨u, near_mono level hu, ?_⟩
  have en := mul_le_mul_of_nonneg_left huE (show 0 ≤ ((n+1:ℕ):ℝ) by positivity)
  have big := (div_lt_iff₀ ht2).mp large
  apply le_trans _ (le_abs_self _)
  nlinarith only [en, big]

end GameUniqueness.EquilibriumCertificates
