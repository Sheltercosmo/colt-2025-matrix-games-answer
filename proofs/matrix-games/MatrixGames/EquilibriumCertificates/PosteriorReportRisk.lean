import MatrixGames.EquilibriumCertificates.PosteriorHitAggregation
import MatrixGames.EquilibriumCertificates.TrimmedReportRisk

/-! # Invalidation by summing the posterior risks of all nonzero row deviations -/
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section

namespace MatrixGames.EquilibriumCertificates

/-- An arbitrary row's posterior interval probability in terms of its actual
score and count. Both may be arbitrarily large. -/
theorem unrestricted_row_interval {d h L z : ℝ} {k : ℕ} (hd : 0 < d) (hh : 1 ≤ h*d^2)
    (hz : k=0 → z=0) (evidence : spikeSlabEvidence h k z ≤ exp (L/50)) :
    (exp (-L/50)*shiftIntervalConstant/h) *
      (((d⁻¹)^2) * exp (-(4*d*|z|+8*d^2*k))) ≤
      (rowPosterior h k z).real (Icc (3*d) (4*d)) := by
  have hp : 0 < h := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg d)]
  haveI := rowPosterior_probability hp k z hz
  haveI := gaussianShiftPrior_probability h hp
  let I := Icc (3*d) (4*d)
  let t := -(4*d*|z|+8*d^2*k)-L/50
  have point (θ : ℝ) (ht : θ ∈ I) : exp t ≤
      exp (θ*z-(k:ℝ)*θ^2/2) / spikeSlabEvidence h k z := by
    have hθ := ht.2
    have tpos : 0 ≤ θ := le_trans (by positivity) ht.1
    have t1 : θ*z ≥ -(4*d*|z|) := by
      have e1 := mul_le_mul_of_nonneg_left (neg_abs_le z) tpos
      have e2 := mul_le_mul_of_nonneg_right hθ (abs_nonneg z)
      nlinarith
    have t2 : (k:ℝ)*θ^2 ≤ (k:ℝ)*(4*d)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tpos hθ 2) (by positivity)
    apply (le_div_iff₀ (spikeSlab_pos h hp k z)).mpr
    refine (mul_le_mul_of_nonneg_left evidence (exp_pos _).le).trans ?_
    rw [← exp_add]
    apply exp_le_exp.mpr
    unfold t
    linarith
  have b : ENNReal.ofReal (exp t) * gaussianShiftPrior h I ≤ rowPosterior h k z I := by
    rw [rowPosterior, withDensity_apply _ measurableSet_Icc]
    calc
      _ = ∫⁻ _ in I, ENNReal.ofReal (exp t) ∂gaussianShiftPrior h := by simp [I]
      _ ≤ _ := lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono
        (fun θ ht => ENNReal.ofReal_le_ofReal (point θ ht)))
  have rb := ENNReal.toReal_mono (measure_ne_top _ _) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at rb
  have prior := (mul_le_mul_of_nonneg_left (gaussianShiftPrior_interval hd hh) (exp_pos t).le).trans rb
  apply le_trans (le_of_eq ?_) prior
  dsimp [t]
  rw [sub_eq_add_neg, exp_add, neg_div]
  ring

end MatrixGames.EquilibriumCertificates

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MatrixGames.EquilibriumCertificates
variable {n m : ℕ}

/-- A drop-in risk bound for the same report, valid at every budget setting.
The conditional hit intensity averages all nonzero row deviations. -/
theorem all_rows_report_risk (A : Fin n → Fin m → ℝ) (ε : ℝ) (x : Answer n m)
    (hp : IsStrategy x.1) (hq : IsStrategy x.2) (xs : List (Fin n × ℝ))
    {b N Z r h L : ℝ} (hr : 0<r) (hh : 0<h) (hL : 0<L)
    (mass : b ≤ rowMarginMass A ε x)
    (margin : ∀ i, x.1 i<1 → r*(1-x.1 i) ≤ rowSlack A ε x.1 x.2 i)
    (scale : 1≤h*r^2) (counts : ∑ i, (recordCount xs i:ℝ) ≤ N)
    (energy : ∑ i, (recordSum xs i)^2 ≤ Z)
    (evidence : ∀ i, spikeSlabEvidence h (recordCount xs i) (recordSum xs i) ≤ exp (L/50)) :
    posteriorRiskFloor h L b N Z r ≤
      (recordPosterior h xs).real {θ | ¬Good (shiftRows A θ) ε x.1 x.2} +
      (recordPosterior h xs).real {θ | r < ∑ i, x.1 i*θ i} := by
  classical
  have cp := shiftIntervalConstant_pos
  by_cases pos : 0 < retainedMass b N Z r L
  swap
  · have ex : 1 ≤ exp (-(exp (-L/20)*shiftIntervalConstant/h * retainedMass b N Z r L)) :=
      Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt pos)))
    exact (sub_nonpos.mpr ex).trans (add_nonneg measureReal_nonneg measureReal_nonneg)
  let I := Finset.univ.filter fun i => x.1 i<1
  let d (i : Fin n) := rowSlack A ε x.1 x.2 i / (1-x.1 i)
  let W := ∑ i ∈ I, ((d i)⁻¹)^2
  let t := L/500
  have tp : 0<t := by dsimp [t]; positivity
  have nn : 0≤N := (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg (recordCount xs i))).trans counts
  have zn : 0≤Z := (Finset.sum_nonneg (fun i _ => sq_nonneg (recordSum xs i))).trans energy
  have r0 : 0≤1/r^2 := by positivity
  have n0 : 0≤N/t := by positivity
  have z0 : 0≤Z/t^2 := by positivity
  have rg : 0 < b-(1/r^2+N/t+Z/t^2) := pos
  have di i (hi : i∈I) : r ≤ d i :=
    (le_div_iff₀ (sub_pos.mpr (Finset.mem_filter.mp hi).2)).2 (margin i (Finset.mem_filter.mp hi).2)
  have massW : rowMarginMass A ε x = W := by
    dsimp [W,I,rowMarginMass]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x.1 i<1 <;> simp [hi,d,div_pow,one_div]
  have bw : b ≤ W := mass.trans massW.le
  have wp : 0<W := by linarith
  have remw : retainedMass b N Z r L ≤ W := by
    change b-(1/r^2+N/t+Z/t^2) ≤ W
    linarith
  have nc : N/t ≤ W := by linarith
  have zc : Z/t^2 ≤ W := by linarith
  have nsum := (Finset.sum_le_univ_sum_of_nonneg (s:=I)
    (fun i => Nat.cast_nonneg (recordCount xs i) (α:=ℝ))).trans counts
  have zsum := (Finset.sum_le_univ_sum_of_nonneg (s:=I) (fun i => sq_nonneg (recordSum xs i))).trans energy
  let penalty := 4 * √((∑ i ∈ I, (recordSum xs i)^2)/W) + 8 * (∑ i ∈ I, (recordCount xs i:ℝ))/W
  have np : (∑ i ∈ I, (recordCount xs i:ℝ))/W ≤ t := by
    apply (div_le_iff₀ wp).mpr
    simpa [mul_comm] using nsum.trans ((div_le_iff₀ tp).mp nc)
  have zp : √((∑ i ∈ I, (recordSum xs i)^2)/W) ≤ t := by
    rw [← Real.sqrt_sq tp.le]
    apply Real.sqrt_le_sqrt
    apply (div_le_iff₀ wp).mpr
    simpa [mul_comm] using zsum.trans ((div_le_iff₀ (sq_pos_of_pos tp)).mp zc)
  have psmall : penalty ≤ 12*t := by
    dsimp [penalty]
    rw [mul_div_assoc]
    linarith only [np,zp]
  let ν (i : Fin n) := rowPosterior h (recordCount xs i) (recordSum xs i)
  haveI (i : Fin n) : IsProbabilityMeasure (ν i) := rowPosterior_probability hh _ _ (no_data_zero_sum xs i)
  let interval (i : Fin n) : Set ℝ := if i∈I then Icc (3*d i) (4*d i) else ∅
  let ρ (i : Fin n) := (ν i).real (interval i)
  have measured (i : Fin n) : MeasurableSet (interval i) := by dsimp [interval]; split <;> measurability
  have cross i v (hin : v ∈ interval i) : rowSlack A ε x.1 x.2 i + r < v := by
    by_cases hi : i∈I
    · simp only [interval,if_pos hi,mem_Icc] at hin
      have mg := di i hi
      have ds : (d i)*(1-x.1 i) = rowSlack A ε x.1 x.2 i := by
        dsimp [d]
        field_simp [(sub_pos.mpr (Finset.mem_filter.mp hi).2).ne']
      nlinarith [hin.1, mul_nonneg (hr.le.trans mg) (hp.1 i)]
    · simp [interval,hi] at hin
  let u := exp (-L/50)*shiftIntervalConstant/h
  have u0 : 0≤u := by dsimp [u]; positivity
  have hit := GameUniqueness.EquilibriumCertificates.PosteriorAggregation.interval_posterior_aggregation I d (recordSum xs)
    (fun i => (recordCount xs i:ℝ)) ρ u W u0 wp (fun i hi => hr.trans_le (di i hi)) rfl
    (fun i hi => by
      simpa only [ρ,ν,interval,if_pos hi,u] using unrestricted_row_interval
        (hr.trans_le (di i hi))
        (scale.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (di i hi) 2) hh.le))
        (no_data_zero_sum xs i) (evidence i))
  have risk := product_shift_invalidation A ε r x.1 hq ν interval measured ρ (fun _ => le_rfl) cross
  have many : exp (-L/20)*shiftIntervalConstant/h * retainedMass b N Z r L ≤ ∑ i, ρ i := by
    have es : exp (-(L/20)) ≤ exp (-(L/50))*exp (-penalty) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      dsimp [t] at psmall
      linarith
    calc
      _ ≤ exp (-L/20)*shiftIntervalConstant/h * W :=
        mul_le_mul_of_nonneg_left remw (by positivity)
      _ ≤ u*W*exp (-penalty) := by
        have e := mul_le_mul_of_nonneg_right es
          (show 0 ≤ shiftIntervalConstant/h * W by positivity)
        calc
          _ = exp (-(L/20)) * (shiftIntervalConstant/h * W) := by rw [neg_div]; ring
          _ ≤ (exp (-(L/50))*exp (-penalty)) * (shiftIntervalConstant/h * W) := e
          _ = _ := by dsimp [u]; rw [neg_div]; ring
      _ ≤ ∑ i ∈ I, ρ i := hit
      _ ≤ ∑ i, ρ i := Finset.sum_le_univ_sum_of_nonneg (fun _ => measureReal_nonneg)
  exact (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg many)) 1).trans risk

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
