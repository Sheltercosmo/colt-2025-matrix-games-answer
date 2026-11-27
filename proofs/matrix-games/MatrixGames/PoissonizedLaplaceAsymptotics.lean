import MatrixGames.PoissonizedScoreEnsemble
import MatrixGames.PoissonLikelihoodUntilting

/-! Gaussian Laplace asymptotics under the actual mixed core law, obtained
by varying the two Poisson dimension intensities. -/
namespace GameUniqueness.PoissonBridge
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BigOperators

noncomputable def correction (n : ℕ) (t : ℝ) : ℝ :=
  (n:ℝ)*(Real.exp (t/Real.sqrt n)-1-t/Real.sqrt n)

theorem correction_nonneg (n : ℕ) (t : ℝ) : 0≤correction n t :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (t/Real.sqrt n)])

private theorem sqrt_grow : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
  simpa [Real.sqrt_eq_rpow,Function.comp_def] using
    (tendsto_rpow_atTop (by norm_num : 0<1/(2:ℝ))).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem correction_limit (t : ℝ) : Tendsto (fun n => correction n t) atTop (𝓝 (t^2/2)) := by
  let x := fun n : ℕ => t/Real.sqrt n
  have h0 : Tendsto x atTop (𝓝 0) := tendsto_const_nhds.div_atTop sqrt_grow
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (show Tendsto (fun n => t^2*|x n|) atTop (𝓝 0) from by simpa using h0.abs.const_mul (t^2))
  filter_upwards [h0.abs.eventually_le_const (show |(0:ℝ)|<1 by norm_num),eventually_gt_atTop 0] with n hx hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx2 : (n:ℝ)*(x n)^2=t^2 := by dsimp [x]; field_simp
  have rem := Real.exp_bound (x := x n) (n := 3) hx (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at rem
  change |(n:ℝ)*(Real.exp (x n)-1-x n) - t^2/2|≤t^2*|x n|
  rw [←hx2]
  have e : (n:ℝ)*(Real.exp (x n)-1-x n) - (n:ℝ)*(x n)^2/2 =
    (n:ℝ)*(Real.exp (x n)-(1+x n+(x n)^2/2)) := by ring
  rw [e,abs_mul,abs_of_nonneg hn'.le,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hn'.le
  have hpow := pow_nonneg (abs_nonneg (x n)) 3
  apply rem.trans
  rw [←sq_abs (x n),←pow_succ]
  nlinarith only [hpow]

noncomputable def linearStat (n : ℕ) (t s : ℝ) (z : State) : ℝ :=
  t*ambientScore n z.2 z.1.1 + s*ambientScore n z.2 z.1.2.1

noncomputable def realCorrection (n : ℕ) (t s : ℝ) (z : State) : ℝ :=
  correction n t * ((z.1.1:ℝ)-1) + correction n s * ((z.1.2.1:ℝ)-1)

private theorem joint_decomposition (n : ℕ) (hn : 0<n) (t s : ℝ) (z : State) :
    jointLog n n (t/Real.sqrt n) (s/Real.sqrt n) z =
      linearStat n t s z + realCorrection n t s z := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold jointLog logFactor intensity linearStat realCorrection ambientScore correction
  simp only [NNReal.coe_natCast,NNReal.coe_mk]
  field_simp; ring

private theorem abs_exp_difference {x y : ℝ} (hx : x≤0) (hy : y≤0) :
    |Real.exp x-Real.exp y|≤|x-y| := by
  wlog h : x≤y generalizing x y
  · rw [abs_sub_comm (Real.exp x),abs_sub_comm x]; exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),abs_of_nonpos (sub_nonpos.mpr h)]
  have hh := Real.add_one_le_exp (x-y)
  have eq : Real.exp x = Real.exp y * Real.exp (x-y) := by rw [←Real.exp_add]; congr 1; ring
  nlinarith only [eq,mul_le_mul_of_nonneg_left hh (Real.exp_pos y).le,
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hy)) (sub_nonneg.mpr h)]

private theorem correction_bounds (n : ℕ) (t s : ℝ) (z : State) (hf : (z.1.1:ℝ)≤1)
    (hg : (z.1.2.1:ℝ)≤1) : -(correction n t+correction n s) ≤ realCorrection n t s z ∧
      realCorrection n t s z ≤ 0 := by
  unfold realCorrection
  constructor
  · nlinarith only [mul_nonneg (correction_nonneg n t) z.1.1.coe_nonneg,mul_nonneg (correction_nonneg n s) z.1.2.1.coe_nonneg]
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (correction_nonneg ..) (sub_nonpos.mpr hf))
      (mul_nonpos_of_nonneg_of_nonpos (correction_nonneg ..) (sub_nonpos.mpr hg))

private theorem intensity_limit (t : ℝ) : Tendsto (fun n : ℕ => (intensity n (t/Real.sqrt n):ℝ)) atTop atTop := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    (show Tendsto (fun n : ℕ => t/Real.sqrt n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop sqrt_grow)
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos (Real.exp_pos 0) h

private theorem exact_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (t s : ℝ) :
    Tendsto (fun n : ℕ => ∫ z, Real.exp (jointLog n n (t/Real.sqrt n) (s/Real.sqrt n) z) ∂ensemble μ n n) atTop (𝓝 1) := by
  simp_rw [real_laplace]
  have H (t : ℝ) := tendsto_const_nhds (x := (1:ℝ)) |>.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp (intensity_limit t))
  simpa using (H t).mul (H s)

theorem exp_linear_int_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) (hn : 0<n) (t s : ℝ) :
    Integrable (fun z => Real.exp (linearStat n t s z)) (ensemble μ n n) ∧
      (∫ z, Real.exp (linearStat n t s z) ∂ensemble μ n n) ≤ Real.exp (correction n t+correction n s) := by
  let J := jointLog n n (t/Real.sqrt n) (s/Real.sqrt n)
  let c := correction n t + correction n s
  have ij : Integrable (fun z => Real.exp (J z)) (ensemble μ n n) := laplace_integrable ..
  have bound : ∀ᵐ z ∂ensemble μ n n, Real.exp (linearStat n t s z) ≤ Real.exp c * Real.exp (J z) := by
    filter_upwards [ensemble_scores μ sym n n] with z h
    rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
    have h' := (correction_bounds n t s z h.1 h.2.1).1
    dsimp only [J,c]; rw [joint_decomposition n hn]; linarith
  have il : Integrable (fun z => Real.exp (linearStat n t s z)) (ensemble μ n n) := by
    refine (ij.const_mul (Real.exp c)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold linearStat ambientScore; fun_prop
    · simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using bound
  refine ⟨il,(integral_mono_ae il (ij.const_mul _) bound).trans ?_⟩
  rw [integral_const_mul,show (∫ z, Real.exp (J z) ∂ensemble μ n n) = _ from real_laplace ..]
  apply mul_le_of_le_one_right (Real.exp_pos c).le
  apply mul_le_one₀ (by linarith [Real.exp_pos (-(intensity n (t/Real.sqrt n):ℝ))])
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))))
  linarith [Real.exp_pos (-(intensity n (s/Real.sqrt n):ℝ))]

private theorem deviation (n : ℕ) (hn : 0<n) (z : State)
    (lo : min (z.1.1:ℝ) (z.1.2.1:ℝ) ≤ 1/2) (hi : 1/2 ≤ max (z.1.1:ℝ) (z.1.2.1:ℝ)) :
    let U := ambientScore n z.2 z.1.1
    let T := ambientScore n z.2 z.1.2.1
    |(z.1.1:ℝ)-1/2| ≤ (|U|+|T|)/Real.sqrt n ∧ |(z.1.2.1:ℝ)-1/2| ≤ (|U|+|T|)/Real.sqrt n := by
  let f : ℝ := z.1.1
  let g : ℝ := z.1.2.1
  let U := ambientScore n z.2 z.1.1
  let T := ambientScore n z.2 z.1.2.1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn'
  have eq : (f-g) = (U-T)/Real.sqrt n := by dsimp [U,T,ambientScore,f,g]; field_simp; ring
  have h : |f-g|≤ (|U|+|T|)/Real.sqrt n := by
    rw [eq,abs_div,abs_of_pos hs]; exact div_le_div_of_nonneg_right (abs_sub _ _) hs.le
  have hh : |f-1/2|≤ |f-g| ∧ |g-1/2|≤ |f-g| := by
    change min f g ≤ _ at lo
    change _ ≤ max f g at hi
    rcases le_total f g with hfg|hgf
    · rw [min_eq_left hfg] at lo; rw [max_eq_right hfg] at hi
      rw [abs_of_nonpos (sub_nonpos.mpr lo),abs_of_nonneg (sub_nonneg.mpr hi),abs_of_nonpos (sub_nonpos.mpr hfg)]
      constructor <;> linarith
    · rw [min_eq_right hgf] at lo; rw [max_eq_left hgf] at hi
      rw [abs_of_nonneg (sub_nonneg.mpr hi),abs_of_nonpos (sub_nonpos.mpr lo),abs_of_nonneg (sub_nonneg.mpr hgf)]
      constructor <;> linarith
  exact ⟨hh.1.trans h,hh.2.trans h⟩

private theorem shifted_bound (t s U T : ℝ) :
    Real.exp (t*U+s*T)*(|U|+|T|) ≤
      Real.exp ((t+1)*U+s*T)+Real.exp ((t-1)*U+s*T) +
      (Real.exp (t*U+(s+1)*T)+Real.exp (t*U+(s-1)*T)) := by
  have h (x : ℝ) : |x| ≤ Real.exp x+Real.exp (-x) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; linarith [Real.add_one_le_exp x,Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.add_one_le_exp (-x),Real.exp_pos x]
  convert mul_le_mul_of_nonneg_left (add_le_add (h U) (h T)) (Real.exp_pos (t*U+s*T)).le using 1
  simp only [mul_add,←Real.exp_add]
  ring_nf

noncomputable def shifted (n : ℕ) (t s : ℝ) (z : State) :=
  Real.exp (linearStat n (t+1) s z) + Real.exp (linearStat n (t-1) s z) +
    (Real.exp (linearStat n t (s+1) z) + Real.exp (linearStat n t (s-1) z))

theorem point_error (n : ℕ) (hn : 0<n) (t s : ℝ) (z : State)
    (hf : (z.1.1:ℝ)≤1) (hg : (z.1.2.1:ℝ)≤1)
    (lo : min (z.1.1:ℝ) (z.1.2.1:ℝ) ≤ 1/2) (hi : 1/2 ≤ max (z.1.1:ℝ) (z.1.2.1:ℝ)) :
    let C := correction n t+correction n s
    |Real.exp (jointLog n n (t/Real.sqrt n) (s/Real.sqrt n) z) -
     Real.exp (-C/2)*Real.exp (linearStat n t s z)| ≤ C /Real.sqrt n * shifted n t s z := by
  let C := correction n t+correction n s
  let Q := realCorrection n t s z
  let L := linearStat n t s z
  let U := ambientScore n z.2 z.1.1
  let T := ambientScore n z.2 z.1.2.1
  have hC : 0≤C := add_nonneg (correction_nonneg ..) (correction_nonneg ..)
  have raw := deviation n hn z lo hi
  have err : |Q - (-C/2)| ≤ C*((|U|+|T|)/Real.sqrt n) := by
    have eq : Q-(-C/2) = correction n t*((z.1.1:ℝ)-1/2)+correction n s*((z.1.2.1:ℝ)-1/2) := by
      dsimp [Q,C,realCorrection]; ring
    rw [eq,add_mul]
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_of_nonneg (correction_nonneg ..)]
    exact add_le_add (mul_le_mul_of_nonneg_left raw.1 (correction_nonneg ..))
      (mul_le_mul_of_nonneg_left raw.2 (correction_nonneg ..))
  change |Real.exp _ - Real.exp (-C/2)*Real.exp L| ≤ _
  rw [joint_decomposition n hn,Real.exp_add,mul_comm (Real.exp (-C/2)),←mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  have gap := (abs_exp_difference (correction_bounds n t s z hf hg).2
    (show -C/2≤0 from div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (by norm_num))).trans err
  calc
    _ ≤ Real.exp L * (C*((|U|+|T|)/Real.sqrt n)) := mul_le_mul_of_nonneg_left gap (Real.exp_pos _).le
    _ = C/Real.sqrt n*(Real.exp L*(|U|+|T|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (shifted_bound t s U T) (div_nonneg hC (Real.sqrt_nonneg _))

private noncomputable def envelope (n : ℕ) (t s : ℝ) := Real.exp (correction n t+correction n s)

/-- The joint Laplace transform of the scores of the actual unnormalized
Poissonized game tends to that of independent N(0,1/2) coordinates.
The discarded zero-dimensional mass tends to zero. -/
theorem mixed_laplace_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (t s : ℝ) :
    Tendsto (fun n : ℕ => ∫ z, Real.exp (linearStat n t s z) ∂ensemble μ n n) atTop
      (𝓝 (Real.exp ((t^2+s^2)/4))) := by
  let C := fun n => correction n t+correction n s
  let a := (t^2+s^2)/2
  have Clim : Tendsto C atTop (𝓝 a) := by
    dsimp only [C,a]; rw [add_div]; exact (correction_limit t).add (correction_limit s)
  have Dlim := Real.continuous_exp.continuousAt.tendsto.comp (Clim.neg.div_const 2)
  let B := fun n => envelope n (t+1) s+envelope n (t-1) s+
    (envelope n t (s+1)+envelope n t (s-1))
  have elim (t s : ℝ) : Tendsto (fun n => envelope n t s) atTop (𝓝 (Real.exp (t^2/2+s^2/2))) :=
    Real.continuous_exp.continuousAt.tendsto.comp ((correction_limit t).add (correction_limit s))
  have elim' := ((elim (t+1) s).add (elim (t-1) s)).add ((elim t (s+1)).add (elim t (s-1)))
  have bound0 : Tendsto (fun n => C n/Real.sqrt n * B n) atTop (𝓝 0) := by
    simpa only [zero_mul] using (Clim.div_atTop sqrt_grow).mul elim'
  let J := fun (n : ℕ) z => Real.exp (jointLog n n (t/Real.sqrt n) (s/Real.sqrt n) z)
  let L := fun n z => Real.exp (linearStat n t s z)
  have err : Tendsto (fun n : ℕ => (∫ z, J n z ∂ensemble μ n n) -
      Real.exp (-C n/2)*(∫ z, L n z ∂ensemble μ n n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ bound0
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hC : 0≤ C n := add_nonneg (correction_nonneg ..) (correction_nonneg ..)
    have H := exp_linear_int_bound μ sym n hn
    have hj : Integrable (J n) (ensemble μ n n) := laplace_integrable ..
    have hl : Integrable (L n) (ensemble μ n n) := (H t s).1
    have hsum : Integrable (shifted n t s) (ensemble μ n n) :=
      ((H (t+1) s).1.add (H (t-1) s).1).add ((H t (s+1)).1.add (H t (s-1)).1)
    have hsumB : (∫ z, shifted n t s z ∂ensemble μ n n) ≤ B n := by
      unfold shifted
      have h1 : Integrable (fun z => Real.exp (linearStat n (t+1) s z)+Real.exp (linearStat n (t-1) s z)) (ensemble μ n n) :=
        (H (t+1) s).1.add (H (t-1) s).1
      have h2 : Integrable (fun z => Real.exp (linearStat n t (s+1) z)+Real.exp (linearStat n t (s-1) z)) (ensemble μ n n) :=
        (H t (s+1)).1.add (H t (s-1)).1
      rw [integral_add h1 h2,
        integral_add (H (t+1) s).1 (H (t-1) s).1,integral_add (H t (s+1)).1 (H t (s-1)).1]
      exact add_le_add (add_le_add (H (t+1) s).2 (H (t-1) s).2) (add_le_add (H t (s+1)).2 (H t (s-1)).2)
    rw [←integral_const_mul,←integral_sub hj (hl.const_mul _)]
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ z, (C n/Real.sqrt n)*shifted n t s z ∂ensemble μ n n := by
        apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hsum.const_mul _)
        filter_upwards [ensemble_scores μ sym n n] with z hz
        exact point_error n hn t s z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
      _ ≤ _ := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hsumB (div_nonneg hC (Real.sqrt_nonneg _))
  have prodLim := (exact_limit μ t s).sub err
  simp only [sub_zero] at prodLim
  have Q := prodLim.div Dlim (Real.exp_ne_zero _)
  have eq : 1/Real.exp (-a/2) = Real.exp ((t^2+s^2)/4) := by rw [one_div,←Real.exp_neg]; dsimp [a]; congr 1; ring
  rw [←eq]
  apply Q.congr' (.of_forall fun n => ?_)
  change ((∫ z, J n z ∂ensemble μ n n)-((∫ z, J n z ∂ensemble μ n n) -
    Real.exp (-C n/2)*(∫ z, L n z ∂ensemble μ n n)))/Real.exp (-C n/2) = _
  rw [sub_sub_cancel,mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

end GameUniqueness.PoissonBridge
