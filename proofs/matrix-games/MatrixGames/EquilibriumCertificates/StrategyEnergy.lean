import MatrixGames.EquilibriumCertificates.SupportEnvelope
import NearOptimalStrategyRigidity

/-! Deterministic transfer from the energy of a near-optimal strategy
to the cost of a certificate, including sparse and atomic games. -/

namespace GameUniqueness.EquilibriumCertificates
open scoped BigOperators ENNReal Topology
open Residual MeasureTheory Filter Real

variable {R C : Type*} [Fintype R] [Fintype C]

private theorem full_mass_average {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : IsStrategy w) {i : ι} (hi : 1 ≤ w i) (f : ι → ℝ) :
    (∑ j, w j * f j) = f i := by
  classical
  have ht := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
  have hz : ∑ j ∈ Finset.univ.erase i, w j = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ.erase i) (fun j _ => hw.1 j)
    linarith [hw.2]
  have hwi : w i = 1 := by linarith [hw.2]
  rw [Finset.sum_eq_single i, hwi, one_mul]
  · intro j _ hji
    have bound := Finset.single_le_sum (s := Finset.univ.erase i) (f := w)
      (fun j _ => hw.1 j) (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
    have : w j = 0 := le_antisymm (bound.trans_eq hz) (hw.1 j)
    simp [this]
  · simp

theorem strict_good {A : R → C → ℝ} {ε : ℝ} (x : StrictAnswer A ε) (hε : 0 ≤ ε) :
    Good A ε x.p x.q := by
  refine ⟨x.rowStrategy, x.colStrategy, ?_, ?_⟩
  · intro i
    by_cases hi : x.p i < 1
    · have h := x.rowStrict i hi
      unfold rowSlack at h
      linarith
    · rw [baseline, full_mass_average x.rowStrategy (le_of_not_gt hi)]
      simpa using hε
  · intro j
    by_cases hj : x.q j < 1
    · have h := x.colStrict j hj
      unfold colSlack at h
      linarith
    · rw [baseline, expectedPay_comm]
      simp_rw [mul_comm (colPay A x.p _) (x.q _)]
      rw [full_mass_average x.colStrategy (le_of_not_gt hj)]
      simpa using hε

theorem security_of_good [Nonempty R] [Nonempty C] {A : R → C → ℝ}
    {p : R → ℝ} {q : C → ℝ} {ε : ℝ} (good : Good A ε p q) :
    RowOptimalAt A (Selector.v A - 2*ε) p ∧ ColOptimalAt A (Selector.v A + 2*ε) q := by
  obtain ⟨hp,hq,hr,hc⟩ := good
  obtain ⟨Hrow,Hcol⟩ := Selector.optimal A
  have rp : RowOptimalAt A (baseline A p q - ε) p := ⟨hp,fun j => by linarith [hc j]⟩
  have cq : ColOptimalAt A (baseline A p q + ε) q := ⟨hq,fun i => by linarith [hr i]⟩
  have l := weak_duality Hrow cq
  have u := weak_duality rp Hcol
  exact ⟨⟨hp, fun j => by linarith [hc j]⟩, ⟨hq, fun i => by linarith [hr i]⟩⟩

theorem row_slack_barycenter (A : R → C → ℝ) (ε : ℝ) {p : R → ℝ} (hp : IsStrategy p)
    (q : C → ℝ) : ∑ i, p i * rowSlack A ε p q i = ε := by
  simp only [rowSlack, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
  change ε + baseline A p q - baseline A p q = ε
  ring

/-- A linear lower supporting function of the reciprocal at ε converts the
barycenter identity into an inverse-square lower bound on all row contrasts. -/
theorem energy_times_row_precision {A : R → C → ℝ} {ε : ℝ} (x : StrictAnswer A ε)
    (he : 0 < ε) (diffuse : ∀ i, x.p i ≤ 1/2) :
    1 ≤ 4 * ε^2 * energy x.p *
      ∑ i, (1-x.p i)^2 / (rowSlack A ε x.p x.q i)^2 := by
  let s := rowSlack A ε x.p x.q
  let f := fun i => (1-x.p i)/s i
  have pos (i) : 0 < s i := x.rowStrict i (lt_of_le_of_lt (diffuse i) (by norm_num))
  have one (i) : 2*ε - s i ≤ 2*ε^2 * f i := by
    dsimp [f]
    rw [← mul_div_assoc, le_div_iff₀ (pos i)]
    nlinarith [sq_nonneg (s i - ε), mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr (diffuse i))]
  have weighted := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (one i) (x.rowStrategy.1 i))
  have bary : ∑ i, x.p i * s i = ε := row_slack_barycenter A ε x.rowStrategy x.q
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x.rowStrategy.2, one_mul, bary] at weighted
  have factor : (∑ i, x.p i * (2*ε^2*f i)) = 2*ε^2*(∑ i, x.p i * f i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [factor] at weighted
  have m : 1 ≤ 2 * ε * (∑ i, x.p i * f i) := by
    apply le_of_mul_le_mul_left (a := ε) _ he
    nlinarith only [weighted]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x.p f
  have cs' := mul_le_mul_of_nonneg_left cs (show 0 ≤ 4 * ε^2 by positivity)
  have sq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) m
  simp only [f, div_pow] at cs'
  change _ ≤ _ * (∑ i, x.p i ^ 2) * _
  dsimp [f] at sq
  nlinarith only [cs',sq]

theorem energy_support (p : R → ℝ) (hp : IsStrategy p) :
    1 ≤ (support p).card * energy p := by
  classical
  let mask := fun i => if 0 < p i then (1:ℝ) else 0
  have each (i) : p i * mask i = p i := by
    by_cases h : 0 < p i
    · simp [mask,h]
    · simp [mask, h, le_antisymm (le_of_not_gt h) (hp.1 i)]
  have count : ∑ i, mask i ^ 2 = ((support p).card : ℝ) := by
    simp [mask, support, Finset.sum_ite, Finset.filter_not]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p mask
  simp only [each, hp.2, one_pow, count] at h
  simpa [energy, mul_comm] using h

end GameUniqueness.EquilibriumCertificates
