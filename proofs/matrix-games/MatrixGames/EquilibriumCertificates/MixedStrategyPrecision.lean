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

end GameUniqueness.EquilibriumCertificates
