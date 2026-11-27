import MatrixGames.GordonReplacementStep
import MatrixGames.IndependentGaussianReplication

/-! Finite Gaussian min-max comparison by independent replication. A
uniform cubic error contracts by a factor 1/sqrt(2) at every replication. -/
open Real MeasureTheory Filter
open scoped BigOperators Topology
namespace GameUniqueness.Gordon
open SmoothMinimax
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A centered finite field realized linearly on a probability space
that supports normalized addition of independent copies. -/
structure Field (I J : Type*) (μ : Measure Ω) where
  draw : Ω → I → J → ℝ
  meas : Measurable draw
  third : ∀ i j, MemLp (fun o => draw o i j) 3 μ
  center : ∀ i j, (∫ o, draw o i j ∂μ) = 0
  midpoint : Ω × Ω → Ω
  preserves : MeasurePreserving midpoint (μ.prod μ) μ
  add_copy : ∀ u v i j, draw (midpoint (u,v)) i j = (draw u i j+draw v i j)/sqrt 2

def shift (x u : I → J → ℝ) (t : ℝ) := fun i j => x i j+u i j*t
def expect (X : Field I J μ) (a b : ℝ) (x : I → J → ℝ) (t : ℝ) :=
  ∫ u, smoothMinMax a b (shift x (X.draw u) t) ∂μ

private theorem integrable_pair (X : Field I J μ) (Y : Field I J ν)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : I → J → ℝ) (t : ℝ) :
    Integrable (fun z : Ω × Ξ => smoothMinMax a b (shift (shift x (X.draw z.1) t) (Y.draw z.2) t))
      (μ.prod ν) := by
  have hfst : MeasurePreserving Prod.fst (μ.prod ν) μ := ⟨measurable_fst,by simp⟩
  have hsnd : MeasurePreserving Prod.snd (μ.prod ν) ν := ⟨measurable_snd,by simp⟩
  apply smooth_integrable _ ha hb
  · change Measurable (fun o : Ω × Ξ => fun i j => x i j + X.draw o.1 i j*t + Y.draw o.2 i j*t)
    have hX := X.meas
    have hY := Y.meas
    fun_prop
  · intro i j
    have hx := (X.third i j).integrable (by norm_num)
    have hy := (Y.third i j).integrable (by norm_num)
    have xl := (hfst.integrable_comp hx.aestronglyMeasurable).2 hx
    have yl := (hsnd.integrable_comp hy.aestronglyMeasurable).2 hy
    exact ((integrable_const _).add (xl.mul_const t)).add (yl.mul_const t)

private theorem carry (X : Field I J μ) (Y : Field I J ν)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : I → J → ℝ) (t : ℝ) :
    Integrable (fun u => expect Y a b (shift x (X.draw u) t) t) μ :=
  (integrable_pair X Y ha hb x t).integral_prod_left

private theorem copy_identity (X : Field I J μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : I → J → ℝ) (t : ℝ) :
    expect X a b x t = ∫ u, expect X a b (shift x (X.draw u) (t/sqrt 2)) (t/sqrt 2) ∂μ := by
  let F := fun u => smoothMinMax a b (shift x (X.draw u) t)
  have hm : Measurable F := by
    apply (smooth_measurable a b).comp
    change Measurable (fun u => fun i j => x i j+X.draw u i j*t)
    have hX := X.meas
    fun_prop
  have eq : (∫ u, F u ∂μ) = ∫ z, F (X.midpoint z) ∂μ.prod μ := by
    rw [←integral_map X.preserves.measurable.aemeasurable hm.aestronglyMeasurable,X.preserves.map_eq]
  change (∫ u, F u ∂μ) = _
  rw [eq]
  conv_rhs => unfold expect
  rw [←integral_prod _ (integrable_pair X X ha hb x (t/sqrt 2))]
  apply integral_congr_ae (.of_forall fun z => ?_)
  rcases z with ⟨u,v⟩
  apply congrArg (smoothMinMax a b)
  funext i j
  simp only [F,shift,X.add_copy]
  ring

private theorem exchange (X : Field I J μ) (Y : Field I J ν) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : I → J → ℝ) (t : ℝ) :
    (∫ u, expect Y a b (shift x (X.draw u) t) t ∂μ) =
      ∫ v, expect X a b (shift x (Y.draw v) t) t ∂ν := by
  change (∫ u, ∫ v, smoothMinMax a b (shift (shift x (X.draw u) t) (Y.draw v) t) ∂ν ∂μ) = _
  rw [integral_integral_swap (integrable_pair X Y ha hb x t)]
  apply integral_congr_ae (.of_forall fun v => ?_)
  apply integral_congr_ae (.of_forall fun u => ?_)
  apply congrArg (smoothMinMax a b)
  funext i j
  simp only [shift]
  ring

private theorem carry_le {Υ : Type*} [MeasurableSpace Υ] {ρ : Measure Υ} [IsProbabilityMeasure ρ]
    (X : Field I J μ) (Y : Field I J ν) (Z : Field I J ρ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : I → J → ℝ) (r e : ℝ) (H : ∀ y, expect X a b y r ≤ expect Y a b y r+e) :
    (∫ z, expect X a b (shift x (Z.draw z) r) r ∂ρ) ≤
      (∫ z, expect Y a b (shift x (Z.draw z) r) r ∂ρ)+e := by
  have h := integral_mono (carry Z X ha hb x r) ((carry Z Y ha hb x r).add (integrable_const e))
    (fun z => H (shift x (Z.draw z) r))
  simpa only [Pi.add_apply,integral_add (carry Z Y ha hb x r) (integrable_const e),
    integral_const,measureReal_univ_eq_one,one_smul] using h

private theorem improve (X : Field I J μ) (Y : Field I J ν)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℝ)
    (H : ∀ x t, expect X a b x t ≤ expect Y a b x t+C*|t|^3) (x : I → J → ℝ) (t : ℝ) :
    expect X a b x t ≤ expect Y a b x t + (C*(sqrt 2)⁻¹)*|t|^3 := by
  let r := t/sqrt 2
  let e := C*|r|^3
  have h₁ := carry_le X Y X ha hb x r e (fun y => H y r)
  rw [exchange X Y ha hb x r] at h₁
  have h₂ := carry_le X Y Y ha hb x r e (fun y => H y r)
  have en : e+e = (C*(sqrt 2)⁻¹)*|t|^3 := by
    dsimp [e,r]
    rw [abs_div,abs_of_pos (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)),div_pow]
    field_simp
    rw [show sqrt 2^3 = 2*sqrt 2 by rw [pow_succ,Real.sq_sqrt (by norm_num)]]
    ring
  rw [copy_identity X ha hb,copy_identity Y ha hb]
  linarith only [h₁,h₂,en]

/-- The smooth one-sided comparison with arbitrary deterministic offsets.
No limiting multivariate normal theorem or formal differentiability under
an integral is needed. -/
theorem smooth_comparison (X : Field I J μ) (Y : Field I J ν)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (same : ∀ i j l, (∫ o, X.draw o i j*X.draw o i l ∂μ) = ∫ o, Y.draw o i j*Y.draw o i l ∂ν)
    (cross : ∀ i j k l, (∫ o, X.draw o i j*X.draw o k l ∂μ) ≤ ∫ o, Y.draw o i j*Y.draw o k l ∂ν)
    (x : I → J → ℝ) (t : ℝ) : expect X a b x t ≤ expect Y a b x t := by
  let C := errorMoment μ a b X.draw + errorMoment ν a b Y.draw
  let r := (sqrt 2)⁻¹
  have bd (k : ℕ) : ∀ z u, expect X a b z u ≤ expect Y a b z u + (C*r^k)*|u|^3 := by
    induction k with
    | zero =>
      simpa only [pow_zero,mul_one] using (fun z u => one_step μ ν ha hb z X.draw Y.draw
        X.meas Y.meas X.third Y.third X.center Y.center same cross u)
    | succ k ih =>
      simpa only [pow_succ,←mul_assoc] using improve X Y ha hb (C*r^k) ih
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; exact inv_lt_one_of_one_lt₀ (lt_sqrt_of_sq_lt (by norm_num))
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul C).mul_const (|t|^3)
  have h := ge_of_tendsto' ((tendsto_const_nhds (x := expect Y a b x t)).add lim) (fun k => bd k x t)
  simpa only [mul_zero,zero_mul,add_zero] using h

theorem minmax_continuous : Continuous (finiteMinMax : (I → J → ℝ) → ℝ) := by
  apply Continuous.finset_inf'_apply
  intro i _
  apply Continuous.finset_sup'_apply
  intro j _
  exact (continuous_apply j).comp (continuous_apply i)

private theorem minmax_integrable (X : Field I J μ) (x : I → J → ℝ) (t : ℝ) :
    Integrable (fun o => finiteMinMax (shift x (X.draw o) t)) μ := by
  let B := fun o => shift x (X.draw o) t
  have hm : Measurable B := by
    have mx := X.meas
    change Measurable (fun o => fun i j => x i j + X.draw o i j*t)
    fun_prop
  have hi (i j) : Integrable (fun o => B o i j) μ :=
    (integrable_const _).add (((X.third i j).integrable (by norm_num)).mul_const t)
  have hs : Integrable (fun o => size (B o)) μ :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hi i j).abs
  apply hs.mono' (minmax_continuous.measurable.comp hm).aestronglyMeasurable
  apply ae_of_all
  intro o
  obtain ⟨i,_,hei⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => Finset.univ.sup' Finset.univ_nonempty (B o i))
  obtain ⟨j,_,hej⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (B o i)
  change |finiteMinMax (B o)| ≤ _
  rw [show finiteMinMax (B o) = B o i j from hei.trans hej]
  exact coord_le_size (B o) i j

private theorem expected_bounds (X : Field I J μ) {r : ℝ} (hr : 0 < r) (x : I → J → ℝ) (t : ℝ) :
    let m := ∫ o, finiteMinMax (shift x (X.draw o) t) ∂μ
    m-log (Fintype.card I)/r ≤ expect X r r x t ∧ expect X r r x t ≤ m+log (Fintype.card J)/r := by
  intro m
  let B := fun o => shift x (X.draw o) t
  have hm : Measurable B := by
    have mx := X.meas
    change Measurable (fun o => fun i j => x i j + X.draw o i j*t)
    fun_prop
  have hi := minmax_integrable X x t
  have hs := smooth_integrable μ hr hr B hm (fun i j => (integrable_const _).add
    (((X.third i j).integrable (by norm_num)).mul_const t))
  have low := integral_mono (hi.sub (integrable_const (Real.log (Fintype.card I)/r))) hs
    (fun o => (smooth_minmax_bounds (B o) hr hr).1)
  have high := integral_mono hs (hi.add (integrable_const (Real.log (Fintype.card J)/r)))
    (fun o => (smooth_minmax_bounds (B o) hr hr).2)
  simpa only [Pi.sub_apply,Pi.add_apply,integral_sub hi (integrable_const _),
    integral_add hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] using And.intro low high

/-- Finite-index Gordon comparison for exactly centered Gaussian fields (or
any fields with the indicated replication property). Both index sets and the
arbitrary deterministic offsets are shared. -/
theorem finite_comparison (X : Field I J μ) (Y : Field I J ν)
    (same : ∀ i j l, (∫ o, X.draw o i j*X.draw o i l ∂μ) = ∫ o, Y.draw o i j*Y.draw o i l ∂ν)
    (cross : ∀ i j k l, (∫ o, X.draw o i j*X.draw o k l ∂μ) ≤ ∫ o, Y.draw o i j*Y.draw o k l ∂ν)
    (x : I → J → ℝ) (t : ℝ) :
    (∫ o, finiteMinMax (shift x (X.draw o) t) ∂μ) ≤
      ∫ o, finiteMinMax (shift x (Y.draw o) t) ∂ν := by
  let M := ∫ o, finiteMinMax (shift x (X.draw o) t) ∂μ
  let N := ∫ o, finiteMinMax (shift x (Y.draw o) t) ∂ν
  let c := log (Fintype.card I)+log (Fintype.card J)
  have h (r : ℝ) (hr : 0 < r) : M ≤ N+c/r := by
    have hl := (expected_bounds X hr x t).1
    have hu := (expected_bounds Y hr x t).2
    have hcomp := smooth_comparison X Y hr hr same cross x t
    change M-log (Fintype.card I)/r ≤ _ at hl
    change _ ≤ N+log (Fintype.card J)/r at hu
    dsimp only [c]
    rw [add_div]
    linarith
  have lim := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
  have H := ge_of_tendsto' ((tendsto_const_nhds (x := N)).add lim)
    (fun k : ℕ => h ((k+1:ℕ):ℝ) (by positivity))
  simpa only [add_zero] using H

end
end GameUniqueness.Gordon
