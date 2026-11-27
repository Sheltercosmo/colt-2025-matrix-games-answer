import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Information projection for a unilateral deviation

The index type can be a rectangle of matrix cells. A deviation is a linear
functional on entry means. For strictly positive observation frequencies, the
least Gaussian information per query needed for strict failure is the value at
the boundary. The proof constructs matrices beyond that boundary at every
positive overshoot. A separate result handles an unobserved relevant cell.
-/

open scoped BigOperators Topology
open Filter Set

namespace EquilibriumCertificates

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The gain associated to a matrix of deviation coefficients. -/
def deviationGain (d a : ι → ℝ) : ℝ := ∑ i, d i * a i

/-- The weighted squared displacement of the vector of entry means. -/
def displacementEnergy (w a b : ι → ℝ) : ℝ := ∑ i, w i * (b i - a i)^2

/-- Per-query Gaussian KL information for an allocation with frequencies `w`. -/
def gaussianInformation (w a b : ι → ℝ) (η : ℝ) : ℝ :=
  displacementEnergy w a b / (2 * η^2)

/-- The variance factor of a contrast for a strictly positive allocation. -/
def designVariance (w d : ι → ℝ) : ℝ := ∑ i, d i ^ 2 / w i

/-- All information costs realized by models under which the deviation strictly
exceeds the allowed gain. -/
def strictFailureCosts (w a d : ι → ℝ) (η ε : ℝ) : Set ℝ :=
  (fun b => gaussianInformation w a b η) '' {b | ε < deviationGain d b}

theorem designVariance_pos {w d : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hd : ∃ i, d i ≠ 0) : 0 < designVariance w d := by
  obtain ⟨j, hj⟩ := hd
  exact Finset.sum_pos' (fun i _ => div_nonneg (sq_nonneg _) (hw i).le)
    ⟨j, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hj) (hw j)⟩

private theorem energy_lower_bound (w a b d : ι → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) :
    2*t*(deviationGain d b - deviationGain d a) - t^2 * designVariance w d
      ≤ displacementEnergy w a b := by
  unfold deviationGain designVariance displacementEnergy
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : 2*t*(d i * b i - d i * a i) - t^2*(d i ^ 2 / w i) =
      w i*(b i - a i)^2 - (w i*(b i-a i)-t*d i)^2/w i := by
    field_simp [(hw i).ne']
    ring
  rw [h]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (hw i).le)

/-- Shifting cell means along the weighted normal increases the deviation by
exactly `t * designVariance w d`. -/
theorem weightedNormal_gain (w a d : ι → ℝ) (t : ℝ) :
    deviationGain d (fun i => a i + t * (d i / w i)) =
      deviationGain d a + t * designVariance w d := by
  unfold deviationGain designVariance
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weightedNormal_energy (w a d : ι → ℝ) (t : ℝ) :
    displacementEnergy w a (fun i => a i + t * (d i / w i)) =
      t^2 * designVariance w d := by
  unfold displacementEnergy designVariance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : w i = 0
  · simp [h]
  · field_simp
    ring

/-- Every nonnegative overshoot of the failure threshold is attained by the
weighted normal, with its exact Gaussian information cost. -/
theorem weightedNormal_at_gain (w a d : ι → ℝ) (η ε r : ℝ)
    (hw : ∀ i, 0 < w i) (hd : ∃ i, d i ≠ 0) :
    ∃ b, deviationGain d b = ε + r ∧ gaussianInformation w a b η =
      (ε - deviationGain d a + r)^2 / (2 * η^2 * designVariance w d) := by
  let t := (ε - deviationGain d a + r) / designVariance w d
  refine ⟨fun i => a i + t * (d i / w i), ?_, ?_⟩
  · rw [weightedNormal_gain w a d]
    dsimp [t]
    field_simp [ne_of_gt (designVariance_pos hw hd)]
    ring
  · unfold gaussianInformation
    rw [weightedNormal_energy]
    dsimp [t]
    by_cases hη : η = 0
    · simp [hη]
    · field_simp [ne_of_gt (designVariance_pos hw hd), hη]
      ring

/-- Information projection onto a strict failure halfspace. A probability
allocation may be substituted for `w`; no normalization is needed for the
algebraic identity. -/
theorem strictFailureCosts_isGLB {w a d : ι → ℝ} {η ε : ℝ}
    (hw : ∀ i, 0 < w i) (hd : ∃ i, d i ≠ 0) (hη : 0 < η)
    (hstrict : deviationGain d a < ε) :
    IsGLB (strictFailureCosts w a d η ε)
      ((ε - deviationGain d a)^2 / (2 * η^2 * designVariance w d)) := by
  let V := designVariance w d
  let s := ε - deviationGain d a
  have hV : 0 < V := designVariance_pos hw hd
  have hs : 0 < s := sub_pos.mpr hstrict
  change IsGLB _ (s^2 / (2 * η^2 * V))
  constructor
  · rintro y ⟨b, hb, rfl⟩
    change ε < deviationGain d b at hb
    have e := energy_lower_bound w a b d hw (s/V)
    change 2*(s/V)*(deviationGain d b - deviationGain d a) - (s/V)^2 * V ≤ _ at e
    have hg : s ≤ deviationGain d b - deviationGain d a := sub_le_sub_right hb.le _
    have ht : 0 ≤ 2*(s/V) := by positivity
    have he : s^2/V ≤ displacementEnergy w a b := calc
      s^2/V = 2*(s/V)*s - (s/V)^2*V := by field_simp [hV.ne']; ring
      _ ≤ 2*(s/V)*(deviationGain d b - deviationGain d a) - (s/V)^2 * V :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hg ht) _
      _ ≤ _ := e
    unfold gaussianInformation
    calc
      s^2 / (2*η^2*V) = (s^2/V)/(2*η^2) := by field_simp [hV.ne', hη.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right he (by positivity)
  · intro z hz
    have hlim : Tendsto (fun r : ℝ => (s+r)^2 / (2*η^2*V)) (𝓝[>] 0)
        (𝓝 (s^2 / (2*η^2*V))) := by
      have hc : Continuous (fun r : ℝ => (s+r)^2 / (2*η^2*V)) := by fun_prop
      simpa only [ContinuousWithinAt, add_zero] using
        hc.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨b, hb, hcost⟩ := weightedNormal_at_gain w a d η ε r hw hd
    exact hz ⟨b, show ε < deviationGain d b by rw [hb]; exact lt_add_of_pos_right _ hr, hcost⟩

/-- Exact infimum form for use with sampling allocations and strategy pairs. -/
theorem strictFailureCosts_sInf {w a d : ι → ℝ} {η ε : ℝ}
    (hw : ∀ i, 0 < w i) (hd : ∃ i, d i ≠ 0) (hη : 0 < η)
    (hstrict : deviationGain d a < ε) :
    sInf (strictFailureCosts w a d η ε) =
      (ε - deviationGain d a)^2 / (2 * η^2 * designVariance w d) := by
  apply (strictFailureCosts_isGLB hw hd hη hstrict).csInf_eq
  obtain ⟨b, hb, _⟩ := weightedNormal_at_gain w a d η ε 1 hw hd
  exact ⟨_, b, show ε < deviationGain d b by rw [hb]; linarith, rfl⟩

/-- A relevant unobserved cell makes the failure cost zero. The alternative is
obtained by changing that cell alone. -/
theorem strictFailureCosts_sInf_of_unobserved {w a d : ι → ℝ} {η ε : ℝ}
    (hw : ∀ i, 0 ≤ w i) (j : ι) (hwj : w j = 0) (hdj : d j ≠ 0) :
    sInf (strictFailureCosts w a d η ε) = 0 := by
  classical
  let t := (ε + 1 - deviationGain d a) / d j
  let b : ι → ℝ := fun i => a i + if i = j then t else 0
  have hGain : deviationGain d b = ε + 1 := by
    have hh : deviationGain d b = deviationGain d a + d j * t := by
      simp [deviationGain, b, mul_add, mul_ite, Finset.sum_add_distrib]
    rw [hh]
    dsimp [t]
    field_simp [hdj]
  have hInfo : gaussianInformation w a b η = 0 := by
    unfold gaussianInformation displacementEnergy
    suffices hh : (∑ i, w i * (b i - a i)^2) = 0 by rw [hh, zero_div]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hij : i = j
    · subst i
      simp [hwj]
    · simp [b, hij]
  have hz : 0 ∈ strictFailureCosts w a d η ε :=
    ⟨b, show ε < deviationGain d b by rw [hGain]; linarith, hInfo⟩
  apply IsLeast.csInf_eq
  refine ⟨hz, ?_⟩
  rintro y ⟨b', _, rfl⟩
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (by positivity)

end

end EquilibriumCertificates
