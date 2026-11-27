import MatrixGames.SaddleUniquenessGeometry
import Mathlib.Probability.Variance
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-! Truncated one-sided payoffs, their deterministic transfer between matrices,
and the norm constant forced by the positive-part Gaussian direction shape. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology
namespace GameUniqueness.Shape

def clip (D t : ℝ) : ℝ := min D (max t 0)

theorem clip_lipschitz (D t u : ℝ) : |clip D t - clip D u| ≤ |t-u| := by
  unfold clip
  apply (abs_min_sub_min_le_max ..).trans
  apply max_le
  · simp
  · exact abs_max_sub_max_le_abs t u 0

variable {R C : Type*} [Fintype R] [Fintype C]

def lossSum (D : ℝ) (A : R → C → ℝ) (x : C → ℝ) : ℝ :=
  ∑ i, clip D (rowPay A x i)

/-- Uniform in D, with no operator-norm bound on a heavy-tailed matrix. -/
theorem loss_transfer (D : ℝ) (A B : R → C → ℝ) (x : C → ℝ) :
    |lossSum D A x - lossSum D B x| ≤ ∑ i, |rowPay (fun i j => A i j - B i j) x i| := by
  unfold lossSum
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  simpa [rowPay, sub_mul, Finset.sum_sub_distrib] using
    clip_lipschitz D (rowPay A x i) (rowPay B x i)

/-- A single uncontrolled row contributes at most the clipping height. -/
theorem one_bad_row (D b : ℝ) (hb : 0 ≤ b) (A : R → C → ℝ) (x : C → ℝ) (i : R)
    (h : ∀ j ≠ i, rowPay A x j ≤ b) :
    lossSum D A x ≤ (Fintype.card R : ℝ) * b + D := by
  classical
  unfold lossSum
  calc
    _ ≤ ∑ j : R, (b + if j = i then D else 0) := Finset.sum_le_sum fun j _ => by
      by_cases hj : j = i
      · simp only [hj, if_true]
        exact (min_le_left _ _).trans (le_add_of_nonneg_left hb)
      · simp only [if_neg hj, add_zero]
        exact (min_le_right D _).trans (max_le (h j hj) hb)
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The bounded difference used when a single entire row is resampled. -/
theorem change_one_row (D : ℝ) (hD : 0 ≤ D) (A B : R → C → ℝ) (i : R)
    (h : ∀ j ≠ i, A j = B j) (x : C → ℝ) :
    |lossSum D A x - lossSum D B x| ≤ D := by
  classical
  have hrow (j) (hj : j ≠ i) : rowPay A x j = rowPay B x j := by simp [rowPay, h j hj]
  unfold lossSum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · have ha : 0 ≤ clip D (rowPay A x i) := le_min hD (le_max_right _ _)
    have hb : 0 ≤ clip D (rowPay B x i) := le_min hD (le_max_right _ _)
    have ha' : clip D (rowPay A x i) ≤ D := min_le_left _ _
    have hb' : clip D (rowPay B x i) ≤ D := min_le_left _ _
    rw [abs_le]
    constructor <;> linarith
  · intro j _ hj
    simp [hrow j hj]
  · simp

noncomputable def worstLoss (S : Set (C → ℝ)) (D : ℝ) (A : R → C → ℝ) : ℝ :=
  sInf (lossSum D A '' S)

private theorem loss_bddBelow (S : Set (C → ℝ)) {D : ℝ} (hD : 0 ≤ D) (A : R → C → ℝ) :
    BddBelow (lossSum D A '' S) := by
  refine ⟨0,?_⟩
  rintro y ⟨x,_,rfl⟩
  exact Finset.sum_nonneg (fun _ _ => le_min hD (le_max_right _ _))

private theorem inf_difference (S : Set (C → ℝ)) (hne : S.Nonempty) {D : ℝ} (hD : 0 ≤ D)
    (A B : R → C → ℝ) (t : ℝ)
    (h : ∀ x ∈ S, |lossSum D A x - lossSum D B x| ≤ t) :
    worstLoss S D A - worstLoss S D B ≤ t := by
  have hle : worstLoss S D A - t ≤ worstLoss S D B := by
    apply le_csInf (hne.image (lossSum D B))
    rintro y ⟨x,hx,rfl⟩
    have hu : worstLoss S D A ≤ lossSum D A x :=
      csInf_le (loss_bddBelow S hD A) ⟨x,hx,rfl⟩
    have hx' := (abs_le.mp (h x hx)).2
    linarith
  linarith

/-- Nonempty direction sets of arbitrary complexity. Taking the infimum
preserves the exact row-resampling sensitivity needed for bounded differences. -/
theorem worstLoss_one_row (S : Set (C → ℝ)) (hne : S.Nonempty) {D : ℝ} (hD : 0 ≤ D)
    (A B : R → C → ℝ) (i : R) (h : ∀ j ≠ i, A j = B j) :
    |worstLoss S D A - worstLoss S D B| ≤ D := by
  apply abs_sub_le_iff.mpr
  exact ⟨inf_difference S hne hD A B D (fun x _ => change_one_row D hD A B i h x),
    inf_difference S hne hD B A D (fun x _ =>
      change_one_row D hD B A i (fun j hj => (h j hj).symm) x)⟩

theorem worstLoss_transfer (S : Set (C → ℝ)) (hne : S.Nonempty) {D : ℝ} (hD : 0 ≤ D)
    (A B : R → C → ℝ) (t : ℝ)
    (h : ∀ x ∈ S, ∑ i, |rowPay (fun i j => A i j-B i j) x i| ≤ t) :
    |worstLoss S D A - worstLoss S D B| ≤ t := by
  have hb (x) (hx : x ∈ S) := (loss_transfer D A B x).trans (h x hx)
  apply abs_sub_le_iff.mpr
  exact ⟨inf_difference S hne hD A B t hb,
    inf_difference S hne hD B A t (fun x hx => by simpa [abs_sub_comm] using hb x hx)⟩

/-- The only probabilistic input in this implication is the uniform objective
gap for the collection of bad directions. -/
theorem nearFeasible_avoids_bad (S : Set (C → ℝ)) {D b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b)
    (A : R → C → ℝ) (x : C → ℝ) (i : R) (h : ∀ j ≠ i, rowPay A x j ≤ b)
    (hgap : (Fintype.card R : ℝ)*b+D < worstLoss S D A) : x ∉ S := by
  intro hx
  have hu : worstLoss S D A ≤ lossSum D A x := csInf_le (loss_bddBelow S hD A) ⟨x,hx,rfl⟩
  exact (not_le_of_gt hgap) (hu.trans (one_bad_row D b hb A x i h))

/-- On every square-integrable coupling the error between the means is at
most the root-mean-squared coordinate error. -/
theorem coupling_mean_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y Z : Ω → ℝ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∫ w, (Y w - Z w)^2 ∂μ ≤ ε^2) :
    |(∫ w, Y w ∂μ) - ∫ w, Z w ∂μ| ≤ ε := by
  have hvar := variance_nonneg (Y-Z) μ
  rw [variance_def' (hY.sub hZ)] at hvar
  have h1 : Integrable Y μ := hY.integrable (by norm_num)
  have h2 : Integrable Z μ := hZ.integrable (by norm_num)
  change 0 ≤ (∫ w, (Y w - Z w)^2 ∂μ) - (∫ w, Y w - Z w ∂μ)^2 at hvar
  rw [integral_sub h1 h2] at hvar
  apply (sq_le_sq₀ (abs_nonneg _) hε).mp
  rw [sq_abs]
  linarith

private theorem gaussian_radial_integral :
    ∫ x : ℝ in Ioi 0, x * Real.exp (-(1/2:ℝ)*x^2) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h := integral_mul_cexp_neg_mul_sq (b := (1/2:ℂ)) (by norm_num)
  norm_num only [show (2:ℂ)*(1/2) = 1 by norm_num, inv_one] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    mul_one_div_cancel, inv_one] using h

/-- Exact first moment of the normalized nonnegative Gaussian direction. -/
theorem gaussian_direction_mean :
    ∫ z, Real.sqrt 2 * max z 0 ∂gaussianReal 0 1 = 1 / Real.sqrt Real.pi := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  let a := Real.sqrt 2 / Real.sqrt (2*Real.pi)
  have hfun : (fun z : ℝ => gaussianPDFReal 0 1 z • (Real.sqrt 2 * max z 0)) =
      (Ioi (0:ℝ)).indicator (fun z => a * (z * Real.exp (-(1/2:ℝ)*z^2))) := by
    funext z
    by_cases hz : 0 < z
    · rw [Set.indicator_of_mem (show z ∈ Ioi (0:ℝ) from hz)]
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul,
        max_eq_left hz.le]
      simp only [a]
      ring_nf
    · rw [Set.indicator_of_not_mem (show z ∉ Ioi (0:ℝ) from hz)]
      simp [max_eq_right (le_of_not_gt hz)]
  rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul, gaussian_radial_integral,
    mul_one]
  dsimp [a]
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
  field_simp

/-- The mean of the empirical normalized coordinates of a simplex vector.
The factor L is its Euclidean norm in the application. -/
theorem direction_mean_identity {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : IsStrategy w) (L : ℝ) (hL : 0 < L) :
    (∑ i, Real.sqrt n * w i / L) / n = (Real.sqrt n * L)⁻¹ := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hs := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [← Finset.sum_div, ← Finset.mul_sum, hw.2, mul_one]
  field_simp
  nlinarith

/-- The exact limiting norm constant forced by convergence of direction means. -/
theorem recover_pi_norm {m L : ℕ → ℝ}
    (hmeans : Tendsto m atTop (𝓝 (1 / Real.sqrt Real.pi)))
    (hid : ∀ n, (m n)⁻¹ = Real.sqrt n * L n) :
    Tendsto (fun n : ℕ => (n:ℝ) * (L n)^2) atTop (𝓝 Real.pi) := by
  have h := (hmeans.inv₀ (by positivity)).pow 2
  have he (n : ℕ) : (m n)⁻¹ ^ 2 = (n:ℝ) * (L n)^2 := by
    rw [hid, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simpa only [he, one_div, inv_inv, Real.sq_sqrt Real.pi_pos.le] using h

/-- Direct sequence formulation for simplex vectors. The normalized coordinate
mean is the first moment of the empirical direction distribution. -/
theorem recover_pi_for_strategies
    (w : (n : ℕ) → Fin (n+1) → ℝ) (hw : ∀ n, IsStrategy (w n))
    (L : ℕ → ℝ) (hL : ∀ n, L n = Real.sqrt (∑ i, (w n i)^2))
    (hs : Tendsto (fun n : ℕ =>
        (∑ i, Real.sqrt (n+1 : ℕ) * w n i / L n) / (n+1 : ℕ))
      atTop (𝓝 (1/Real.sqrt Real.pi))) :
    Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ) * ∑ i, (w n i)^2) atTop (𝓝 Real.pi) := by
  have hnorm n : 0 < L n := by
    rw [hL]
    apply Real.sqrt_pos.mpr
    by_contra! H
    have hz (j : Fin (n+1)) : (w n j)^2 = 0 :=
      le_antisymm ((Finset.single_le_sum (fun i _ => sq_nonneg (w n i)) (Finset.mem_univ j)).trans H)
        (sq_nonneg _)
    have hzero (j : Fin (n+1)) : w n j = 0 := by simpa using hz j
    have hsum := (hw n).2
    simp [hzero] at hsum
  have HM (n : ℕ) := direction_mean_identity (Nat.zero_lt_succ n) (hw n) (L n) (hnorm n)
  simp only [HM] at hs
  have H := (hs.inv₀ (by positivity)).pow 2
  simp only [inv_inv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hL,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), one_div,
    Real.sq_sqrt Real.pi_pos.le] at H
  exact H

/-- An explicit Wasserstein coupling version. The first marginal chooses an
index uniformly and the second is standard Gaussian. Couplings may change
with dimension; only their mean-square distortion is required to vanish. -/
theorem recover_pi_from_couplings
    (w : (n : ℕ) → Fin (n+1) → ℝ) (hw : ∀ n, IsStrategy (w n))
    (L : ℕ → ℝ) (hL : ∀ n, L n = Real.sqrt (∑ i, (w n i)^2))
    (P : (n : ℕ) → Measure (Fin (n+1) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (hx : ∀ n (i : Fin (n+1)), (Measure.map Prod.fst (P n)).real {i} = ((n+1:ℕ):ℝ)⁻¹)
    (hz : ∀ n, Measure.map Prod.snd (P n) = gaussianReal 0 1)
    (hY : ∀ n : ℕ, MemLp (fun t : Fin (n+1) × ℝ => Real.sqrt (n+1:ℕ) * w n t.1 / L n) 2 (P n))
    (hZ : ∀ n : ℕ, MemLp (fun t : Fin (n+1) × ℝ => Real.sqrt 2 * max t.2 0) 2 (P n))
    (ε : ℕ → ℝ) (he : ∀ n, 0 ≤ ε n) (he0 : Tendsto ε atTop (𝓝 0))
    (hcost : ∀ n : ℕ, ∫ t, (Real.sqrt (n+1:ℕ)*w n t.1 / L n -
      Real.sqrt 2 * max t.2 0)^2 ∂P n ≤ (ε n)^2) :
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ) * ∑ i, (w n i)^2) atTop (𝓝 Real.pi) := by
  apply recover_pi_for_strategies w hw L hL
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ he0
  intro n
  let Y := fun i : Fin (n+1) => Real.sqrt (n+1:ℕ) * w n i / L n
  let Z := fun z : ℝ => Real.sqrt 2 * max z 0
  have hym : AEStronglyMeasurable Y (Measure.map Prod.fst (P n)) :=
    Integrable.of_finite.aestronglyMeasurable
  have hzm : AEStronglyMeasurable Z (Measure.map Prod.snd (P n)) :=
    ((continuous_const.mul (continuous_id.max continuous_const)).aestronglyMeasurable)
  have HY : (∫ t, Y t.1 ∂P n) = (∑ i, Y i) / (n+1:ℕ) := by
    rw [← integral_map measurable_fst.aemeasurable hym,
      integral_fintype _ Integrable.of_finite]
    simp only [hx, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
  have HZ : (∫ t, Z t.2 ∂P n) = 1 / Real.sqrt Real.pi := by
    rw [← integral_map measurable_snd.aemeasurable hzm, hz]
    exact gaussian_direction_mean
  have H := coupling_mean_error (P n) (fun t => Y t.1) (fun t => Z t.2)
    (hY n) (hZ n) (he n) (hcost n)
  rw [HY,HZ] at H
  exact H

end GameUniqueness.Shape
