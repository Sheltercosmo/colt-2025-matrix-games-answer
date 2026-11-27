import MatrixGames.EquilibriumCertificates.StrategyEnergy

/-! # Precision cost from the energy and largest weight of a strict answer -/
namespace GameUniqueness.EquilibriumCertificates
open scoped BigOperators
open Residual

theorem precision_of_weight_cap {R C : Type*} [Fintype R] [Fintype C]
    {A : R → C → ℝ} {ε a : ℝ} (x : StrictAnswer A ε) (he : 0 < ε)
    (ha : a < 1) (cap : ∀ i, x.p i ≤ a) :
    (1-a)^2 ≤ ε^2 * energy x.p * ∑ i, ((1-x.p i)/rowSlack A ε x.p x.q i)^2 := by
  let s := rowSlack A ε x.p x.q
  let f := fun i => (1-x.p i)/s i
  have pos i : 0 < s i := x.rowStrict i (lt_of_le_of_lt (cap i) ha)
  have tangent i : (1-a)*(2*ε-s i) ≤ ε^2 * f i := by
    dsimp only [f]
    rw [← mul_div_assoc, le_div_iff₀ (pos i)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg (s i-ε)),
      mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr (cap i))]
  have weighted := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (tangent i) (x.rowStrategy.1 i))
  have bary : ∑ i, x.p i * s i = ε := row_slack_barycenter A ε x.rowStrategy x.q
  have avg : 1-a ≤ ε * ∑ i, x.p i * f i := by
    simp_rw [show ∀ i, x.p i * ((1-a)*(2*ε-s i)) =
        (1-a)*(2*ε*x.p i - x.p i*s i) by intro i; ring,
      show ∀ i, x.p i * (ε^2*f i) = ε^2*(x.p i*f i) by intro i; ring] at weighted
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, x.rowStrategy.2, bary] at weighted
    apply le_of_mul_le_mul_left (a := ε) _ he
    nlinarith only [weighted]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x.p f
  have bound := mul_self_le_mul_self (sub_nonneg.mpr ha.le) avg
  change _ ≤ ε^2 * (∑ i, x.p i^2) * ∑ i, (f i)^2
  nlinarith only [bound, mul_le_mul_of_nonneg_left cs (sq_nonneg ε)]

/-- The energy of the row strategy controls both charges of the same certificate.
Every supported row exposes all columns, and the cap bounds the sensitivity of
each row deviation from below. The statement applies to rectangular boards. -/
theorem row_energy_certificate_bounds {R C : Type*} [Fintype R] [Fintype C]
    {A : R → C → ℝ} {ε a : ℝ} (x : StrictAnswer A ε) (η : ℝ) (he : 0 < ε)
    (ha : a < 1) (cap : ∀ i, x.p i ≤ a) :
    (Fintype.card C : ℝ) ≤ energy x.p * (footprint x : ℝ) ∧
    η^2 * (1-a)^2 ≤ ε^2 * energy x.p * (precision η x).toReal := by
  classical
  have en : 0 ≤ energy x.p := Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · have cells : Fintype.card C * (support x.p).card ≤ footprint x := by
      simp [footprint, cellCount]
    have count : (Fintype.card C : ℝ) * (support x.p).card ≤ footprint x := by
      exact_mod_cast cells
    have mass := mul_le_mul_of_nonneg_left (energy_support x.p x.rowStrategy)
      (show (0:ℝ) ≤ Fintype.card C by positivity)
    nlinarith only [mass, mul_le_mul_of_nonneg_left count en]
  · let rows := ∑ i, (1-x.p i)^2 / (rowSlack A ε x.p x.q i)^2
    have cols : 0 ≤ ∑ j, if x.q j < 1 then
        (1-x.q j)^2 / (colSlack A ε x.p x.q j)^2 else 0 := by
      apply Finset.sum_nonneg
      intro j _
      split <;> positivity
    have rowCharge : η^2 * rows ≤ (precision η x).toReal := by
      have active (i) := (cap i).trans_lt ha
      simp only [precision, if_pos, active]
      rw [ENNReal.toReal_ofReal (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right cols) (sq_nonneg η)
    have rowBound : (1-a)^2 ≤ ε^2 * energy x.p * rows := by
      simpa only [rows, div_pow] using precision_of_weight_cap x he ha cap
    calc
      η^2 * (1-a)^2 ≤ η^2 * (ε^2 * energy x.p * rows) :=
        mul_le_mul_of_nonneg_left rowBound (sq_nonneg η)
      _ = (ε^2 * energy x.p) * (η^2 * rows) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rowCharge (mul_nonneg (sq_nonneg ε) en)

end GameUniqueness.EquilibriumCertificates
