import MatrixGames.GameValueSignRankIdentity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace GameUniqueness.TieRates
open MeasureTheory Set RankGame
open scoped Classical ENNReal BigOperators

theorem iid_restrict {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (e : J ↪ I) :
    MeasurePreserving (fun (x : I → X) j => x (e j))
      (Measure.pi fun _ : I => μ) (Measure.pi fun _ : J => μ) := by
  classical
  have hm : Measurable (fun (x : I → X) j => x (e j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (e j))
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro s hs
  let E := Equiv.ofInjective e e.injective
  let S := fun i : I => if h : i ∈ Set.range e then s (E.symm ⟨i,h⟩) else univ
  have hS (j : J) : S (e j) = s j := by
    have h : e j ∈ Set.range e := ⟨j,rfl⟩
    dsimp only [S]
    rw [dif_pos h]
    exact congrArg s (E.symm_apply_apply j)
  have he : (fun (x : I → X) j => x (e j)) ⁻¹' Set.univ.pi s = Set.univ.pi S := by
    ext x
    constructor
    · intro h i _
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        rw [hS]
        exact h j (Set.mem_univ j)
      · simp only [S,dif_neg hi,mem_univ]
    · exact fun h j _ => hS j ▸ h (e j) (Set.mem_univ _)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ ((Finset.univ : Finset J).image e))
    (f := fun i => μ (S i)) (by
      intro i _ hi
      have h : i ∉ Set.range e := by simpa using hi
      simp only [S,dif_neg h,measure_univ])]
  rw [Finset.prod_image (fun a _ b _ h => e.injective h)]
  simp_rw [hS]

theorem iid_select_square (μ : Measure ℝ) [IsProbabilityMeasure μ] {k n : ℕ}
    (r c : Fin k ↪ Fin n) :
    MeasurePreserving (fun (b : Board n) (j i : Fin k) => b (c j) (r i))
      (iidColumns μ n) (iidColumns μ k) := by
  let cut := iid_restrict (Measure.pi fun _ : Fin n => μ) c
  let f := fun (x : Fin k → Fin n → ℝ) (j i : Fin k) => x j (r i)
  let ν := Measure.pi fun _ : Fin n => μ
  let η := Measure.pi fun _ : Fin k => μ
  have hm : Measurable f := measurable_pi_lambda _ fun j =>
    (iid_restrict μ r).measurable.comp (measurable_pi_apply j)
  have h : MeasurePreserving f (Measure.pi fun _ : Fin k => ν) (Measure.pi fun _ : Fin k => η) := by
    refine ⟨hm,(Measure.pi_eq ?_).symm⟩
    intro s hs
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have he : f ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j => (fun (x : Fin n → ℝ) i => x (r i)) ⁻¹' s j) := by ext; rfl
    rw [he,Measure.pi_pi]
    exact Finset.prod_congr rfl fun j _ => (iid_restrict μ r).measure_preimage (hs j).nullMeasurableSet
  exact h.comp cut

def singular (k : ℕ) : Set (Board k) := {b | Matrix.det (n := Fin k) b = 0}

theorem singular_measurable (k : ℕ) : MeasurableSet (singular k) := by
  have hc : Continuous (fun b : Board k => (b : Matrix (Fin k) (Fin k) ℝ)) := continuous_id
  exact hc.matrix_det.measurable (measurableSet_singleton 0)

noncomputable def pick {n k : ℕ} (I : Finset (Fin n)) (hk : k ≤ I.card) : Fin k ↪ ↑I :=
  (Fin.castLEEmb hk).trans (I.equivFin.symm.toEmbedding)

private noncomputable def embed {n k : ℕ} (I : Finset (Fin n)) (hk : k ≤ I.card) : Fin k ↪ Fin n :=
  (pick I hk).trans ⟨Subtype.val, Subtype.val_injective⟩

noncomputable def block {n : ℕ} (I J : Finset (Fin n)) (b : Board n) :
    Board (min I.card J.card) := fun j i =>
  b (embed J (min_le_right ..) j) (embed I (min_le_left ..) i)

theorem rank_subblock {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix α β ℝ) (r : γ → α) (c : γ → β) :
    (M.submatrix r c).rank ≤ M.rank := by
  classical
  let U := (1 : Matrix α α ℝ).submatrix r id
  let W := (1 : Matrix β β ℝ).submatrix id c
  have hrow : U * M = M.submatrix r id := Matrix.one_submatrix_mul r (Equiv.refl _) M
  have hcol : (M.submatrix r id) * W = M.submatrix r c :=
    Matrix.mul_submatrix_one (Equiv.refl _) c (M.submatrix r id)
  rw [← hcol, ← hrow]
  exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..)

theorem rank_defect_requires_singular {n : ℕ} (b : Board n) (I J : Finset (Fin n))
    (h : (selectedMatrix b I J).rank < min I.card J.card) : block I J b ∈ singular _ := by
  classical
  by_contra he
  have hdet : (Matrix.det (block I J b)) ≠ 0 := he
  have hfull := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
  have hr := rank_subblock (selectedMatrix b I J)
    (pick I (min_le_left ..)) (pick J (min_le_right ..))
  change (Matrix.transpose (block I J b)).rank ≤ _ at hr
  rw [Matrix.rank_transpose,hfull,Fintype.card_fin] at hr
  omega

theorem defect_requires_singular {n : ℕ} (b : Board n) (I J : Finset (Fin n))
    (h : oddDefect b I J) : block I J b ∈ singular _ := by
  apply rank_defect_requires_singular
  have hd := h.2
  omega

theorem iid_block (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (I J : Finset (Fin n)) :
    MeasurePreserving (block I J) (iidColumns μ n) (iidColumns μ (min I.card J.card)) :=
    iid_select_square μ (embed I (min_le_left ..)) (embed J (min_le_right ..))

theorem weighted_subset_sum {R : Type*} [CommSemiring R] (b : R) (n : ℕ) :
    (∑ I : Finset (Fin n), b ^ I.card) = (1+b)^n := by
  simpa using (Finset.prod_one_add (s := (Finset.univ : Finset (Fin n))) (f := fun _ => b)).symm

/-- A square singularity bound at fixed cell law transfers to the exact tie event.
For b < 1 the right-hand side decays exponentially. -/
theorem tie_le_of_square_singularity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) (C b : ℝ≥0∞)
    (hsq : ∀ k : ℕ, iidColumns μ k (singular k) ≤ C * b^k) {n : ℕ} (hn : 0 < n) :
    iidColumns μ n {A | boardValue hn A = 0} ≤ 8 * C * ((1 + b) / 2)^n := by
  classical
  let ν := iidColumns μ n
  let F := fun (I J : Finset (Fin n)) => (block I J) ⁻¹' singular (min I.card J.card)
  have hp (I J : Finset (Fin n)) : MeasurePreserving (block I J) ν (iidColumns μ (min I.card J.card)) :=
    iid_select_square μ (embed I (min_le_left ..)) (embed J (min_le_right ..))
  have hm (I J : Finset (Fin n)) : MeasurableSet (F I J) := (hp I J).measurable (singular_measurable _)
  let G := fun (I J : Finset (Fin n)) => (F I J).indicator (fun _ => (4 : ℝ≥0∞))
  have hG (I J) : Measurable (G I J) := measurable_const.indicator (hm I J)
  have ht := iid_tie_rank_parity μ hsymm hn
  have hu : (2 : ℝ≥0∞)^n * (2^n * ν {A | boardValue hn A = 0}) ≤
      ∫⁻ A, ∑ I, ∑ J, G I J A ∂ν := by
    rw [ht]
    apply lintegral_mono
    intro A
    apply Finset.sum_le_sum
    intro I _
    apply Finset.sum_le_sum
    intro J _
    by_cases hd : oddDefect A I J
    · have hh : A ∈ F I J := defect_requires_singular A I J hd
      simp [hd, G, hh]
    · simp [hd]
  have hsum (I J : Finset (Fin n)) : (∫⁻ A, G I J A ∂ν) ≤ 4*C*(b^I.card+b^J.card) := by
    rw [show (∫⁻ A, G I J A ∂ν) = 4 * ν (F I J) from lintegral_indicator_const (hm I J) 4]
    rw [(hp I J).measure_preimage (singular_measurable _).nullMeasurableSet]
    have hmin : b^(min I.card J.card) ≤ b^I.card+b^J.card := by
      rcases le_total I.card J.card with h|h
      · rw [min_eq_left h]; exact le_add_right le_rfl
      · rw [min_eq_right h]; exact le_add_left le_rfl
    rw [mul_assoc]
    exact mul_le_mul_left' ((hsq _).trans (mul_le_mul_left' hmin _)) _
  rw [lintegral_finset_sum _ (fun I _ => Finset.measurable_sum _ (fun J _ => hG I J))] at hu
  simp_rw [lintegral_finset_sum _ (fun J _ => hG _ J)] at hu
  have hbnd := hu.trans (Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun J _ => hsum I J)))
  have alg : (∑ I : Finset (Fin n), ∑ J : Finset (Fin n), 4*C*(b^I.card+b^J.card)) =
      8*C*(2^n*(1+b)^n) := by
    simp_rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_finset,Fintype.card_fin,weighted_subset_sum,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← Finset.mul_sum]
    rw [weighted_subset_sum b n]
    ring
  rw [alg] at hbnd
  have h₂ : (2 : ℝ≥0∞)^n ≠ 0 := by simp
  have hfin : (2 : ℝ≥0∞)^n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  apply (ENNReal.mul_le_mul_left h₂ hfin).mp
  apply (ENNReal.mul_le_mul_left h₂ hfin).mp
  refine hbnd.trans_eq ?_
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
  simp only [← div_eq_mul_inv]
  have hcancel := ENNReal.mul_div_cancel (a := (2 : ℝ≥0∞)^n) (b := (1+b)^n) h₂ hfin
  calc
    8*C*(2^n*(1+b)^n) = 8*C*(2^n*(2^n*((1+b)^n/2^n))) := by rw [hcancel]
    _ = _ := by ac_rfl

noncomputable def diagonalTransform (b : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)^2 * b^k) / 4^n

noncomputable def transformedBase (b : ℝ) : ℝ := (1 + Real.sqrt b)^2 / 4

/-- Matching upper and lower exponential rates for the square-size diagonal of
the independent binomial masks. Only a factor n+1 is lost at finite n. -/
theorem diagonal_sandwich {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (transformedBase b)^n / (n+1) ≤ diagonalTransform b n ∧
    diagonalTransform b n ≤ (transformedBase b)^n := by
  let f := fun k : ℕ => (Real.sqrt b)^k * n.choose k
  let s := Finset.range (n+1)
  have hsum : (∑ k ∈ s, f k) = (1+Real.sqrt b)^n := by
    simpa [f,s, add_comm (1 : ℝ) (Real.sqrt b)] using ((Commute.all (Real.sqrt b) 1).add_pow n).symm
  have hpow (k) : f k ^ 2 = (n.choose k : ℝ)^2 * b^k := by
    rw [show f k = _ from rfl, mul_pow, pow_right_comm, Real.sq_sqrt hb, mul_comm]
  have hlo := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  have hhi := Finset.sum_sq_le_sq_sum_of_nonneg (s := s) (f := f) (fun i _ => by dsimp [f]; positivity)
  rw [hsum] at hlo hhi
  simp_rw [hpow] at hlo hhi
  simp only [s,Finset.card_range,Nat.cast_add,Nat.cast_one] at hlo hhi
  have hbase : (transformedBase b)^n = ((1+Real.sqrt b)^n)^2 / 4^n := by
    rw [transformedBase,div_pow,pow_right_comm]
  rw [hbase]
  unfold diagonalTransform
  constructor
  · apply (div_le_iff₀ (by positivity : (0:ℝ)<n+1)).mpr
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by simpa [mul_comm] using hlo) (by positivity)
  · exact div_le_div_of_nonneg_right hhi (by positivity)

open Filter Topology in
theorem diagonal_root_limit {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => (diagonalTransform b n) ^ (1/(n:ℝ))) atTop (𝓝 (transformedBase b)) := by
  have hbase : 0 ≤ transformedBase b := by unfold transformedBase; positivity
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ)+1) ^ (1/(n:ℝ))) atTop (𝓝 1) := by
    have hx : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using (tendsto_rpow_div_mul_add 1 1 (-1) (by norm_num)).comp hx
  have hr (n : ℕ) (hn : 0 < n) :
      ((transformedBase b)^n) ^ (1/(n:ℝ)) = transformedBase b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
    have hnr : (n:ℝ) ≠ 0 := by positivity
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => transformedBase b / (((n:ℝ)+1) ^ (1/(n:ℝ))))
    (h := fun _ : ℕ => transformedBase b)
  · simpa using (tendsto_const_nhds (x := transformedBase b)).div hlim one_ne_zero
  · exact tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hlo := (diagonal_sandwich hb n).1
    have ha := Real.rpow_le_rpow (show 0 ≤ transformedBase b ^ n / ((n:ℝ)+1) by positivity) hlo
      (show 0 ≤ 1/(n:ℝ) by positivity)
    rwa [Real.div_rpow (by positivity) (by positivity), hr n hn] at ha
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have ha := Real.rpow_le_rpow (show 0 ≤ diagonalTransform b n by unfold diagonalTransform; positivity)
      (diagonal_sandwich hb n).2 (show 0 ≤ 1/(n:ℝ) by positivity)
    rwa [hr n hn] at ha

end GameUniqueness.TieRates
