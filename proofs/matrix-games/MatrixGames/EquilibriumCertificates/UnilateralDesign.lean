import MatrixGames.EquilibriumCertificates.GaussianProjection
import MatrixGames.EquilibriumCertificates.SupportEnvelope
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Experimental designs for unilateral deviations -/

open scoped BigOperators Topology ENNReal
open EquilibriumCertificates Set Filter

namespace GameUniqueness.EquilibriumCertificates
noncomputable section
variable {R C I K : Type*} [Fintype R] [Fintype C] [Fintype I] [Fintype K]

def unitWeight [DecidableEq I] (i k : I) : ℝ := if k = i then 1 else 0

def rowDeviation [DecidableEq R] (p : R → ℝ) (q : C → ℝ) (i : R) (c : R × C) : ℝ :=
  (unitWeight i c.1 - p c.1) * q c.2

def colDeviation [DecidableEq C] (p : R → ℝ) (q : C → ℝ) (j : C) (c : R × C) : ℝ :=
  p c.1 * (q c.2 - unitWeight j c.2)

theorem rowDeviation_gain [DecidableEq R] (p : R → ℝ) (q : C → ℝ)
    (A : R → C → ℝ) (i : R) :
    deviationGain (rowDeviation p q i) (Function.uncurry A) = rowPay A q i - baseline A p q := by
  simp only [deviationGain, Fintype.sum_prod_type, rowDeviation, Function.uncurry_apply_pair,
    baseline, rowPay, sub_mul, Finset.sum_sub_distrib, mul_assoc]
  simp_rw [← Finset.mul_sum]
  simp [unitWeight, ite_mul, mul_comm (q _) (A _ _)]

theorem colDeviation_gain [DecidableEq C] (p : R → ℝ) (q : C → ℝ)
    (A : R → C → ℝ) (j : C) :
    deviationGain (colDeviation p q j) (Function.uncurry A) = baseline A p q - colPay A p j := by
  simp only [deviationGain, Fintype.sum_prod_type, colDeviation, Function.uncurry_apply_pair,
    baseline, rowPay, colPay, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc]
  simp [unitWeight, ite_mul, ← Finset.mul_sum, mul_comm (q _) (A _ _)]

private theorem strategy_le_one {p : I → ℝ} (hp : IsStrategy p) (i : I) : p i ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

private theorem unitWeight_l1 [DecidableEq I] {p : I → ℝ} (hp : IsStrategy p) (i : I) :
    (∑ k, |unitWeight i k - p k|) = 2*(1-p i) := by
  have h : ∀ k, |unitWeight i k - p k| = p k + if k = i then 1-2*p i else 0 := by
    intro k
    by_cases e : k = i
    · subst k
      simp [unitWeight, abs_of_nonneg (sub_nonneg.mpr (strategy_le_one hp i))]
      ring
    · simp [unitWeight, e, abs_of_nonneg (hp.1 k)]
  simp [h, Finset.sum_add_distrib, hp.2]
  ring

theorem rowDeviation_l1 [DecidableEq R] {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) (i : R) :
    (∑ c, |rowDeviation p q i c|) = 2*(1-p i) := by
  simp only [Fintype.sum_prod_type, rowDeviation, abs_mul]
  simp_rw [abs_of_nonneg (hq.1 _), ← Finset.mul_sum, hq.2, mul_one]
  exact unitWeight_l1 hp i

theorem colDeviation_l1 [DecidableEq C] {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) (j : C) :
    (∑ c, |colDeviation p q j c|) = 2*(1-q j) := by
  simp only [Fintype.sum_prod_type_right, colDeviation, abs_mul]
  simp_rw [abs_of_nonneg (hp.1 _), ← Finset.sum_mul, hp.2, one_mul, abs_sub_comm (q _) _]
  exact unitWeight_l1 hq j

/-- Squared contrast variances achievable simultaneously at a positive
allocation. The smoothing parameter makes every cell frequency positive. -/
theorem exists_positive_design [Nonempty I] (u : K → I → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ∀ k, designVariance w (u k) ≤ (∑ l, (∑ i, |u l i|)^2) + Fintype.card I * ρ := by
  let v (k : K) := ∑ i, |u k i|
  let mass (i : I) := ∑ k, |u k i| * v k
  let B := (∑ k, (v k)^2) + Fintype.card I * ρ
  have hv k : 0 ≤ v k := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hm i : 0 ≤ mass i := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hv k)
  have hB : 0 < B := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => sq_nonneg _)
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hρ)
  have hmass : ∑ i, mass i = ∑ k, (v k)^2 := by
    unfold mass
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    simp [v, sq]
  refine ⟨fun i => (mass i + ρ)/B, fun i => div_pos (by linarith [hm i]) hB, ?_, ?_⟩
  · rw [← Finset.sum_div, Finset.sum_add_distrib, hmass]
    simp [B, hB.ne', ← Nat.cast_smul_eq_nsmul ℝ]
  · intro k
    by_cases h : v k = 0
    · have hu (i : I) : u k i = 0 := by
        have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (u k j))
          (Finset.mem_univ i)
        exact abs_nonpos_iff.mp (this.trans h.le)
      simp only [designVariance, hu, zero_pow (by decide : 2 ≠ 0), zero_div, Finset.sum_const_zero]
      exact hB.le
    · have hk : 0 < v k := lt_of_le_of_ne (hv k) (Ne.symm h)
      change (∑ i, (u k i)^2 / ((mass i + ρ)/B)) ≤ B
      calc
        _ ≤ ∑ i, (|u k i|/v k)*B := by
          apply Finset.sum_le_sum
          intro i _
          have hc : |u k i| * v k ≤ mass i := Finset.single_le_sum
            (fun l _ => mul_nonneg (abs_nonneg (u l i)) (hv l)) (Finset.mem_univ k)
          have hi : 0 < mass i + ρ := add_pos_of_nonneg_of_pos (hm i) hρ
          rw [div_div_eq_mul_div, div_mul_eq_mul_div]
          apply (div_le_div_iff₀ hi hk).mpr
          have aux := mul_le_mul_of_nonneg_left (hc.trans (le_add_of_nonneg_right hρ.le))
            (abs_nonneg (u k i))
          rw [← mul_assoc, abs_mul_abs_self] at aux
          nlinarith [mul_le_mul_of_nonneg_right aux hB.le]
        _ = B := by rw [← Finset.sum_mul, ← Finset.sum_div, show ∑ i, |u k i| = v k from rfl,
                          div_self hk.ne', one_mul]

/-- Common upper bounds on the normalized variances of all deviations. -/
def achievableBounds (u : K → I → ℝ) : Set ℝ := {T | ∃ w : I → ℝ,
  (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ ∀ k, designVariance w (u k) ≤ T}

omit [Fintype K] in
private theorem achievableBounds_bddBelow [Nonempty K] (u : K → I → ℝ) :
    BddBelow (achievableBounds u) := by
  refine ⟨0, ?_⟩
  rintro T ⟨w, hw, _, hT⟩
  exact (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le).trans
    (hT (Classical.choice ‹Nonempty K›))

private theorem achievableBounds_nonempty [Nonempty I] (u : K → I → ℝ) :
    (achievableBounds u).Nonempty := by
  obtain ⟨w, hw, hsum, hc⟩ := exists_positive_design u zero_lt_one
  exact ⟨_, w, hw, hsum, hc⟩

theorem optimalVariance_le_sum_l1_sq [Nonempty I] [Nonempty K] (u : K → I → ℝ) :
    sInf (achievableBounds u) ≤ ∑ k, (∑ i, |u k i|)^2 := by
  let H := ∑ k, (∑ i, |u k i|)^2
  change sInf _ ≤ H
  have hc : Continuous (fun ρ : ℝ => H + Fintype.card I * ρ) := by fun_prop
  have ht : Tendsto (fun ρ : ℝ => H + Fintype.card I * ρ) (𝓝[>] 0) (𝓝 H) := by
    simpa only [ContinuousWithinAt, mul_zero, add_zero] using
      hc.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  obtain ⟨w, hw, hsum, hwc⟩ := exists_positive_design u (show 0 < ρ from hρ)
  exact csInf_le (achievableBounds_bddBelow _) ⟨w, hw, hsum, hwc⟩

/-- Disjoint row blocks impose additive costs on any feasible design. -/
private theorem disjoint_block_lower [Nonempty C] (w : R × C → ℝ)
    (u : R → R × C → ℝ) (hw : ∀ c, 0 < w c) (hs : ∑ c, w c = 1) (T : ℝ)
    (hT : ∀ i, designVariance w (u i) ≤ T) :
    ∑ i, (∑ j, u i (i,j))^2 ≤ T := by
  have step (i : R) : (∑ j, u i (i,j))^2 ≤ T * ∑ j, w (i,j) := by
    have hm : 0 < ∑ j : C, w (i,j) := Finset.sum_pos (fun _ _ => hw _) Finset.univ_nonempty
    apply (div_le_iff₀ hm).mp
    refine (Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun j => u i (i,j))
      (fun j _ => hw (i,j))).trans ?_
    apply le_trans _ (hT i)
    unfold designVariance
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (sq_nonneg (u i (a,j))) (hw _).le) (Finset.mem_univ i)
  calc
    _ ≤ ∑ i, T * ∑ j, w (i,j) := Finset.sum_le_sum fun i _ => step i
    _ = T := by rw [← Finset.mul_sum, ← Fintype.sum_prod_type, hs, mul_one]

variable [DecidableEq R] [DecidableEq C] {A : R → C → ℝ} {ε : ℝ}

def rowScale (x : StrictAnswer A ε) (i : R) : ℝ :=
  if x.p i < 1 then 1 / rowSlack A ε x.p x.q i else 0

def colScale (x : StrictAnswer A ε) (j : C) : ℝ :=
  if x.q j < 1 then 1 / colSlack A ε x.p x.q j else 0

def normalizedDeviation (x : StrictAnswer A ε) : R ⊕ C → R × C → ℝ
  | Sum.inl i, c => rowScale x i * rowDeviation x.p x.q i c
  | Sum.inr j, c => colScale x j * colDeviation x.p x.q j c

/-- The continuous-design characteristic time for the fixed strict answer.
An upper variance bound is required simultaneously for every normalized
unilateral deviation under the same allocation. -/
def fixedDesignTime (η : ℝ) (x : StrictAnswer A ε) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * η^2 * sInf (achievableBounds (normalizedDeviation x)))

omit [DecidableEq R] [DecidableEq C] in
private theorem precision_eq (η : ℝ) (x : StrictAnswer A ε) :
    precision η x = ENNReal.ofReal (η^2 *
       ((∑ i, (rowScale x i * (1-x.p i))^2) + ∑ j, (colScale x j * (1-x.q j))^2)) := by
  unfold precision
  congr 2
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : x.p i < 1 <;> simp [rowScale, h, mul_pow, div_pow, div_eq_inv_mul]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : x.q j < 1 <;> simp [colScale, h, mul_pow, div_pow, div_eq_inv_mul]

private theorem normalized_l1_sq (x : StrictAnswer A ε) :
    (∑ k, (∑ c, |normalizedDeviation x k c|)^2) =
      4 * ((∑ i, (rowScale x i * (1-x.p i))^2) + ∑ j, (colScale x j * (1-x.q j))^2) := by
  rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [normalizedDeviation, abs_mul, ← Finset.mul_sum, rowDeviation_l1 x.rowStrategy x.colStrategy,
      mul_pow, sq_abs]
    ring
  · apply Finset.sum_congr rfl
    intro j _
    simp only [normalizedDeviation, abs_mul, ← Finset.mul_sum, colDeviation_l1 x.rowStrategy x.colStrategy,
      mul_pow, sq_abs]
    ring

/-- The squared one-norms of all normalized deviations are exactly four
times the precision term in unit noise. -/
theorem precision_normalized_deviations (η : ℝ) (x : StrictAnswer A ε) :
    precision η x = ENNReal.ofReal (η^2*(∑ k, (∑ c, |normalizedDeviation x k c|)^2)/4) := by
  rw [precision_eq,normalized_l1_sq]
  congr 1
  ring

theorem fixedDesignTime_le_eight_precision [Nonempty R] [Nonempty C]
    (η : ℝ) (x : StrictAnswer A ε) :
    fixedDesignTime η x ≤ 8 * precision η x := by
  rw [fixedDesignTime, precision_eq]
  rw [show (8 : ℝ≥0∞) = ENNReal.ofReal (8 : ℝ) by norm_num]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
  apply ENNReal.ofReal_le_ofReal
  have h := optimalVariance_le_sum_l1_sq (normalizedDeviation x)
  rw [normalized_l1_sq] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*η^2)).trans_eq (by ring)

theorem precision_le_fixedDesignTime [Nonempty R] [Nonempty C] (η : ℝ) (x : StrictAnswer A ε) :
    precision η x ≤ fixedDesignTime η x := by
  rw [precision_eq, fixedDesignTime]
  apply ENNReal.ofReal_le_ofReal
  let L := (∑ i, (rowScale x i * (1-x.p i))^2) + ∑ j, (colScale x j * (1-x.q j))^2
  suffices hc : L/2 ≤ sInf (achievableBounds (normalizedDeviation x)) by
    change η^2 * L ≤ _
    calc
      η^2 * L = (2 * η^2) * (L/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  apply le_csInf (achievableBounds_nonempty _)
  rintro T ⟨w, hw, hs, hT⟩
  have hr := disjoint_block_lower w (fun i => normalizedDeviation x (Sum.inl i)) hw hs T
    (fun i => hT (.inl i))
  simp only [normalizedDeviation, rowDeviation, unitWeight, if_true, ← mul_assoc, ← Finset.mul_sum,
    x.colStrategy.2, mul_one] at hr
  let w' : C × R → ℝ := fun c => w (c.2,c.1)
  have hs' : ∑ c, w' c = 1 := by
    rw [Fintype.sum_prod_type_right]
    rwa [Fintype.sum_prod_type] at hs
  let u' : C → C × R → ℝ := fun j c => normalizedDeviation x (.inr j) (c.2,c.1)
  have ht' j : designVariance w' (u' j) ≤ T := by
    have orig := hT (.inr j)
    rw [designVariance, Fintype.sum_prod_type_right]
    rwa [designVariance, Fintype.sum_prod_type] at orig
  have hc := disjoint_block_lower w' u' (fun c => hw _) hs' T ht'
  have hcol j : (∑ i, u' j (j,i)) = colScale x j * (x.q j-1) := by
    simp only [u', normalizedDeviation, colDeviation, unitWeight, if_true]
    rw [← Finset.mul_sum, ← Finset.sum_mul, x.rowStrategy.2, one_mul]
  simp_rw [hcol] at hc
  have hneg j : (colScale x j * (x.q j - 1))^2 = (colScale x j * (1-x.q j))^2 := by ring
  simp_rw [hneg] at hc
  dsimp [L]
  linarith

/-- For a genuine strategy pair the bad models form precisely the union of
the strict unilateral failure halfspaces. -/
theorem not_good_iff_deviation (x : StrictAnswer A ε) (B : R → C → ℝ) :
    ¬ Good B ε x.p x.q ↔
      (∃ i, ε < deviationGain (rowDeviation x.p x.q i) (Function.uncurry B)) ∨
      (∃ j, ε < deviationGain (colDeviation x.p x.q j) (Function.uncurry B)) := by
  classical
  simp only [Good, x.rowStrategy, x.colStrategy, true_and, rowDeviation_gain,
    colDeviation_gain, not_and_or, not_forall, not_le]

omit [DecidableEq C] in
theorem rowFailure_information (x : StrictAnswer A ε) {i : R} (hi : x.p i < 1)
    {η : ℝ} (hη : 0 < η) {w : R × C → ℝ} (hw : ∀ c, 0 < w c) :
    sInf (strictFailureCosts w (Function.uncurry A) (rowDeviation x.p x.q i) η ε) =
      (rowSlack A ε x.p x.q i)^2 / (2 * η^2 * designVariance w (rowDeviation x.p x.q i)) := by
  have hD : ∃ c, rowDeviation x.p x.q i c ≠ 0 := by
    by_contra! h
    have hnorm := rowDeviation_l1 x.rowStrategy x.colStrategy i
    simp only [h, abs_zero, Finset.sum_const_zero] at hnorm
    linarith
  rw [strictFailureCosts_sInf hw hD hη (by
    rw [rowDeviation_gain]
    have hs := x.rowStrict i hi
    unfold rowSlack at hs
    linarith), rowDeviation_gain]
  unfold rowSlack
  ring

omit [DecidableEq R] in
theorem colFailure_information (x : StrictAnswer A ε) {j : C} (hj : x.q j < 1)
    {η : ℝ} (hη : 0 < η) {w : R × C → ℝ} (hw : ∀ c, 0 < w c) :
    sInf (strictFailureCosts w (Function.uncurry A) (colDeviation x.p x.q j) η ε) =
      (colSlack A ε x.p x.q j)^2 / (2 * η^2 * designVariance w (colDeviation x.p x.q j)) := by
  have hD : ∃ c, colDeviation x.p x.q j c ≠ 0 := by
    by_contra! h
    have hnorm := colDeviation_l1 x.rowStrategy x.colStrategy j
    simp only [h, abs_zero, Finset.sum_const_zero] at hnorm
    linarith
  rw [strictFailureCosts_sInf hw hD hη (by
    rw [colDeviation_gain]
    have hs := x.colStrict j hj
    unfold colSlack at hs
    linarith), colDeviation_gain]
  unfold colSlack
  ring

end
end GameUniqueness.EquilibriumCertificates
