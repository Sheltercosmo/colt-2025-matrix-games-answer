import MatrixGames.EquilibriumCertificates.AdditivePayoffCertificate
import MatrixGames.EquilibriumCertificates.PayoffCubeFaces

/-! # Tolerance transport and additive approximations

A uniform entrywise error of at most r is absorbed by increasing the tolerance
by 2r without changing the report or increasing its precision cost. Applying
this comparison in both directions gives explicit bounds from an additive fit.
-/

namespace GameUniqueness.EquilibriumCertificates.NearAdditive

open scoped BigOperators ENNReal NNReal
variable {n m : ℕ} {A B : Fin n → Fin m → ℝ} {r ε ε' : ℝ}

/-- Transporting a fixed strategy pair increases each regret by at most 2r. -/
theorem slack_transport {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) (close : ∀ i j, |B i j - A i j| ≤ r)
    (budget : ε + 2*r ≤ ε') :
    (∀ i, rowSlack A ε p q i ≤ rowSlack B ε' p q i) ∧
    (∀ j, colSlack A ε p q j ≤ colSlack B ε' p q j) := by
  have row := CubeCover.row_shift hq close
  have col (j) : |colPay B p j - colPay A p j| ≤ r := by
    simpa only [colPay, rowPay, mul_comm] using
      CubeCover.row_shift hp (A := fun j i => A i j) (B := fun j i => B i j)
        (fun j i => close i j) j
  have base : |baseline B p q - baseline A p q| ≤ r := calc
    _ = |∑ i, p i * (rowPay B q i - rowPay A q i)| := by
      simp [baseline, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |p i * (rowPay B q i - rowPay A q i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i * r := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (hp.1 i)]
      exact mul_le_mul_of_nonneg_left (row i) (hp.1 i)
    _ = r := by rw [← Finset.sum_mul, hp.2, one_mul]
  constructor
  · intro i
    unfold rowSlack
    linarith [(abs_le.mp base).1, (abs_le.mp (row i)).2]
  · intro j
    unfold colSlack
    linarith [(abs_le.mp base).2, (abs_le.mp (col j)).1]

private theorem compare_charge {I : Type*} [Fintype I] (w s t : I → ℝ)
    (pos : ∀ i, w i < 1 → 0 < s i) (order : ∀ i, s i ≤ t i) :
    (∑ i, if w i < 1 then (1-w i)^2 / (t i)^2 else 0) ≤
      ∑ i, if w i < 1 then (1-w i)^2 / (s i)^2 else 0 := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : w i < 1
  · simp only [if_pos h]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (pos i h))
      (pow_le_pow_left₀ (pos i h).le (order i) 2)
  · simp [h]

/-- A comparison of certificate envelopes on arbitrary nearby boards. -/
theorem envelope_transport (η : ℝ) (L : ℝ≥0∞)
    (close : ∀ i j, |B i j - A i j| ≤ r) (budget : ε + 2*r ≤ ε') :
    certificateEnvelope B ε' η L ≤ certificateEnvelope A ε η L := by
  apply le_iInf
  intro x
  obtain ⟨rows, cols⟩ := slack_transport x.rowStrategy x.colStrategy close budget
  let y : StrictAnswer B ε' := ⟨x.p, x.q, x.rowStrategy, x.colStrategy,
    fun i hi => (x.rowStrict i hi).trans_le (rows i),
    fun j hj => (x.colStrict j hj).trans_le (cols j)⟩
  have charge : precision η y ≤ precision η x := by
    unfold precision
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg η)
    exact add_le_add (compare_charge _ _ _ x.rowStrict rows)
      (compare_charge _ _ _ x.colStrict cols)
  refine (iInf_le (fun z : StrictAnswer B ε' => (footprint z : ℝ≥0∞) + L * precision η z) y).trans ?_
  exact add_le_add (le_refl _) (mul_le_mul_left' charge L)

/-- All quantities bracketing the envelope are computed from the two additive
vectors, their maximizing/minimizing indices, and an entrywise error bound. -/
theorem additive_fit_bounds (A : Fin n → Fin m → ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ)
    (i₀ : Fin n) (j₀ : Fin m) (bestR : ∀ i, u i ≤ u i₀) (bestC : ∀ j, v j₀ ≤ v j)
    (close : ∀ i j, |A i j - additivePayoff u v i j| ≤ r) (hr : 0 ≤ r)
    (hε : 2*r < ε) (η : ℝ) (L : ℝ≥0∞) :
    let K := (cellCount n m 1 1 : ℝ≥0∞)
    K + L * ENNReal.ofReal (η^2 * additiveGapSum u v i₀ j₀ (ε + 2*r) / 2)
        ≤ certificateEnvelope A ε η L ∧
      certificateEnvelope A ε η L
        ≤ K + L * ENNReal.ofReal (η^2 * additiveGapSum u v i₀ j₀ (ε - 2*r)) := by
  have lower := (additive_certificate_bounds_sharp u v i₀ j₀ bestR bestC
    (show 0 < ε + 2*r by linarith) η L).1
  have upper := (additive_certificate_bounds_sharp u v i₀ j₀ bestR bestC
    (sub_pos.mpr hε) η L).2
  simp only [Fintype.card_fin] at lower upper
  have rev (i j) : |additivePayoff u v i j - A i j| ≤ r := by simpa [abs_sub_comm] using close i j
  exact ⟨lower.trans (envelope_transport η L rev le_rfl),
    (envelope_transport η L close (show ε - 2*r + 2*r ≤ ε by linarith)).trans upper⟩

/-- Operational bounds on the noisy-query optimum, with global correctness on
all boards and arbitrary admissible cell laws. -/
theorem additive_fit_pointwise_bounds [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ)
    (i₀ : Fin n) (j₀ : Fin m) (bestR : ∀ i, u i ≤ u i₀) (bestC : ∀ j, v j₀ ≤ v j)
    (close : ∀ i j, |A i j - additivePayoff u v i j| ≤ r) (hr : 0 ≤ r)
    (hε : 2*r < ε) {c : ℝ≥0} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) (small : δ ≤ 1/10) :
    let K := (cellCount n m 1 1 : ℝ≥0∞)
    let L := ENNReal.ofReal (Real.log (1/δ))
    let T := AdaptiveExperiment.pointwise A c ε δ
    K + L * ENNReal.ofReal ((c : ℝ) * additiveGapSum u v i₀ j₀ (ε + 2*r) / 2)
        ≤ ENNReal.ofReal AdaptiveExperiment.extractionConstant * T ∧
      T ≤ 27648 * (K + L * ENNReal.ofReal
        ((c : ℝ) * additiveGapSum u v i₀ j₀ (ε - 2*r))) := by
  have fit := additive_fit_bounds A u v i₀ j₀ bestR bestC close hr hε (Real.sqrt c)
    (ENNReal.ofReal (Real.log (1/δ)))
  have scale : (Real.sqrt (c : ℝ))^2 = (c : ℝ) := Real.sq_sqrt (show 0 ≤ (c : ℝ) from c.property)
  obtain ⟨lower, upper⟩ := AdaptiveExperiment.pointwise_certificate_bounds A hc
    (show 0 < ε by linarith) hδ small
  constructor
  · simpa only [scale] using fit.1.trans lower
  · simpa only [scale] using upper.trans (mul_le_mul_left' fit.2 27648)

end GameUniqueness.EquilibriumCertificates.NearAdditive
