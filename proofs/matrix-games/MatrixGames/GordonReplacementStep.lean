import MatrixGames.GordonMinimaxCurvature

/-! Integrating the Hessian against an arbitrary covariance structure
and obtaining the uniform one-step soft-min-max comparison. -/
open MeasureTheory Real
open scoped BigOperators ENNReal
namespace GameUniqueness.Gordon
open SmoothMinimax
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

private theorem lp_avg (μ : Measure Ω) {p : ℝ≥0∞} (w : I → ℝ) (X : Ω → I → ℝ)
    (hx : ∀ i, MemLp (fun o => X o i) p μ) : MemLp (fun o => avg w (X o)) p μ :=
  memLp_finset_sum _ (fun i _ => (hx i).const_mul (w i))

private theorem int_avg (μ : Measure Ω) (w : I → ℝ) (X : Ω → I → ℝ)
    (hx : ∀ i, Integrable (fun o => X o i) μ) :
    (∫ o, avg w (X o) ∂μ) = avg w (fun i => ∫ o, X o i ∂μ) := by
  simp only [avg,integral_finset_sum _ (fun i _ => (hx i).const_mul (w i)),integral_const_mul]

private theorem int_cross (μ : Measure Ω) (w : I → ℝ) (v : J → ℝ) (X : Ω → I → ℝ) (Y : Ω → J → ℝ)
    (hx : ∀ i, MemLp (fun o => X o i) 2 μ) (hy : ∀ j, MemLp (fun o => Y o j) 2 μ) :
    (∫ o, avg w (X o)*avg v (Y o) ∂μ) =
      avg w (fun i => avg v (fun j => ∫ o, X o i*Y o j ∂μ)) := by
  have e (o) : avg w (X o)*avg v (Y o) = avg w (fun i => avg v (fun j => X o i*Y o j)) := by
    simp only [avg,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hij (i j) : Integrable (fun o => X o i*Y o j) μ := (hx i).integrable_mul (hy j)
  have hi (i) : Integrable (fun o => avg v (fun j => X o i*Y o j)) μ :=
    integrable_finset_sum _ (fun j _ => (hij i j).const_mul _)
  simp_rw [e]
  rw [int_avg _ _ _ hi]
  congr 1
  funext i
  exact int_avg _ _ _ (hij i)

private theorem avg_mono (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {x y : I → ℝ}
    (h : ∀ i, x i ≤ y i) : avg w x ≤ avg w y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

private def covForm (_P : I → ℝ) (Q : I → J → ℝ)
    (C : I → J → I → J → ℝ) (i k : I) :=
  avg (Q i) (fun j => avg (Q k) (fun l => C i j k l))

private def traceForm (a b : ℝ) (P : I → ℝ) (Q : I → J → ℝ) (C : I → J → I → J → ℝ) :=
  b*avg P (fun i => avg (Q i) (fun j => C i j i j)) -
    (a+b)*avg P (fun i => covForm P Q C i i) +
    a*avg P (fun i => avg P (fun k => covForm P Q C i k))

private theorem integrated_curvature (μ : Measure Ω) (a b : ℝ) (x : I → J → ℝ) (X : Ω → I → J → ℝ)
    (hx : ∀ i j, MemLp (fun o => X o i j) 2 μ) :
    let C := fun i j k l => ∫ o, X o i j*X o k l ∂μ
    (∫ o, curvature a b x (X o) ∂μ) = traceForm a b (outerW a b x) (innerW b x) C := by
  intro C
  let P := outerW a b x
  let Q := innerW b x
  let R := fun o i => avg (Q i) (X o i)
  let D := fun o i => avg (Q i) (fun j => (X o i j)^2)
  have hr i : MemLp (fun o => R o i) 2 μ := lp_avg _ _ _ (hx i)
  have hD i : Integrable (fun o => D o i) μ :=
    integrable_finset_sum _ (fun j _ => (hx i j).integrable_sq.const_mul _)
  have h₁ : Integrable (fun o => avg P (D o)) μ := integrable_finset_sum _ fun i _ => (hD i).const_mul _
  have h₂ : Integrable (fun o => avg P (fun i => (R o i)^2)) μ :=
    integrable_finset_sum _ fun i _ => (hr i).integrable_sq.const_mul _
  have h₃ : Integrable (fun o => (avg P (R o))^2) μ := (lp_avg _ _ _ hr).integrable_sq
  have er (i k) : (∫ o, R o i*R o k ∂μ) = covForm P Q C i k :=
    int_cross _ _ _ _ _ (hx i) (hx k)
  have ed i : (∫ o, D o i ∂μ) = avg (Q i) (fun j => C i j i j) := by
    simpa only [D,C,sq] using int_avg μ (Q i) (fun o j => (X o i j)^2) (fun j => (hx i j).integrable_sq)
  change (∫ o, b*avg P (D o)-(a+b)*avg P (fun i => (R o i)^2)+a*(avg P (R o))^2 ∂μ) = _
  rw [integral_add (f := fun o => b*avg P (D o)-(a+b)*avg P (fun i => (R o i)^2))
    ((h₁.const_mul b).sub (h₂.const_mul (a+b))) (h₃.const_mul a),
    integral_sub (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,
    int_avg _ _ _ hD,int_avg _ _ _ (fun i => (hr i).integrable_sq)]
  simp only [ed,sq,er,int_cross μ P P R R hr hr,traceForm]
  rfl

/-- Same covariances for the same minimizing index cancel exactly, regardless
of the maximizing indices. Off-block covariances enter with positive weight. -/
theorem curvature_order [Nonempty I] [Nonempty J] (μ : Measure Ω) (ν : Measure Ξ)
    {a b : ℝ} (ha : 0 ≤ a) (x : I → J → ℝ) (X : Ω → I → J → ℝ) (Y : Ξ → I → J → ℝ)
    (hx : ∀ i j, MemLp (fun o => X o i j) 2 μ) (hy : ∀ i j, MemLp (fun o => Y o i j) 2 ν)
    (same : ∀ i j l, (∫ o, X o i j*X o i l ∂μ) = ∫ o, Y o i j*Y o i l ∂ν)
    (cross : ∀ i j k l, (∫ o, X o i j*X o k l ∂μ) ≤ ∫ o, Y o i j*Y o k l ∂ν) :
    (∫ o, curvature a b x (X o) ∂μ) ≤ ∫ o, curvature a b x (Y o) ∂ν := by
  rw [integrated_curvature μ a b x X hx,integrated_curvature ν a b x Y hy]
  let P := outerW a b x
  let Q := innerW b x
  let C := fun i j k l => ∫ o, X o i j*X o k l ∂μ
  let D := fun i j k l => ∫ o, Y o i j*Y o k l ∂ν
  have hP i : 0 ≤ P i := (weight_pos ..).le
  have hQ i j : 0 ≤ Q i j := (weight_pos ..).le
  have eq₁ i : (fun j => C i j i j) = fun j => D i j i j := funext fun j => same i j j
  have eq₂ i : covForm P Q C i i = covForm P Q D i i := by
    unfold covForm
    exact congrArg (avg (Q i)) (funext fun j => congrArg (avg (Q i)) (funext fun l => same i j l))
  change traceForm a b P Q C ≤ traceForm a b P Q D
  simp only [traceForm,eq₁,eq₂,add_le_add_iff_left]
  exact mul_le_mul_of_nonneg_left (avg_mono P hP (fun i => avg_mono P hP (fun k =>
    avg_mono (Q i) (hQ i) (fun j => avg_mono (Q k) (hQ k) (fun l => cross i j k l))))) ha

private theorem int_gradient (μ : Measure Ω) [IsProbabilityMeasure μ] (a b : ℝ) (x : I → J → ℝ)
    (X : Ω → I → J → ℝ) (hx : ∀ i j, Integrable (fun o => X o i j) μ)
    (h0 : ∀ i j, (∫ o, X o i j ∂μ) = 0) : (∫ o, gradient a b x (X o) ∂μ) = 0 := by
  have hr i : Integrable (fun o => rowMean b x (X o) i) μ :=
    integrable_finset_sum _ (fun j _ => (hx i j).const_mul _)
  unfold gradient
  rw [int_avg _ _ _ hr]
  have he i : (∫ o, rowMean b x (X o) i ∂μ) = 0 := by
    change (∫ o, avg (innerW b x i) (X o i) ∂μ) = _
    rw [int_avg _ _ _ (hx i)]
    simp [h0,avg]
  simp [he,avg]

def size (x : I → J → ℝ) := ∑ i, ∑ j, |x i j|

theorem size_nonneg (x : I → J → ℝ) : 0 ≤ size x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coord_le_size (x : I → J → ℝ) (i : I) (j : J) : |x i j| ≤ size x :=
  (Finset.single_le_sum (f := fun j => |x i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |x i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem size_lp (μ : Measure Ω) {p : ℝ≥0∞} (X : Ω → I → J → ℝ)
    (hX : ∀ i j, MemLp (fun o => X o i j) p μ) : MemLp (fun o => size (X o)) p μ := by
  apply memLp_finset_sum
  intro i _
  exact memLp_finset_sum _ fun j _ => (hX i j).norm

theorem size_cube_integrable (μ : Measure Ω) (X : Ω → I → J → ℝ)
    (hX : ∀ i j, MemLp (fun o => X o i j) 3 μ) : Integrable (fun o => (size (X o))^3) μ := by
  simpa only [Real.norm_eq_abs,abs_of_nonneg (size_nonneg _)] using
    (size_lp μ X hX).integrable_norm_pow (p := 3) (by norm_num)

theorem smooth_measurable (a b : ℝ) : Measurable (smoothMinMax a b : (I → J → ℝ) → ℝ) := by
  unfold smoothMinMax soft
  fun_prop

theorem smooth_integrable [Nonempty I] [Nonempty J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (X : Ω → I → J → ℝ) (hm : Measurable X)
    (hX : ∀ i j, Integrable (fun o => X o i j) μ) : Integrable (fun o => smoothMinMax a b (X o)) μ := by
  let A := Real.log (Fintype.card I)/a
  let B := Real.log (Fintype.card J)/b
  have la : 0 ≤ A := div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))) ha.le
  have lb : 0 ≤ B := div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J))) hb.le
  have sz : Integrable (fun o => size (X o)) μ :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hX i j).abs
  apply (sz.add (integrable_const (A+B))).mono' ((smooth_measurable a b).comp hm).aestronglyMeasurable
  apply ae_of_all
  intro o
  obtain ⟨i,_,hei⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => Finset.univ.sup' Finset.univ_nonempty (X o i))
  obtain ⟨j,_,hej⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (X o i)
  have he : finiteMinMax (X o) = X o i j := hei.trans hej
  obtain ⟨h₁,h₂⟩ := smooth_minmax_bounds (X o) ha hb
  change finiteMinMax (X o)-A ≤ _ at h₁
  change _ ≤ finiteMinMax (X o)+B at h₂
  rw [he] at h₁ h₂
  have hcoord := abs_le.mp (coord_le_size (X o) i j)
  change |smoothMinMax a b (X o)| ≤ size (X o)+(A+B)
  exact abs_le.mpr ⟨by linarith [hcoord.1],by linarith [hcoord.2]⟩

private theorem jet_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (a b : ℝ) (x : I → J → ℝ)
    (X : Ω → I → J → ℝ) (hx : ∀ i j, MemLp (fun o => X o i j) 2 μ) :
    Integrable (fun o => gradient a b x (X o)) μ ∧ Integrable (fun o => curvature a b x (X o)) μ := by
  let P := outerW a b x
  let Q := innerW b x
  let R := fun o i => avg (Q i) (X o i)
  have hr i : MemLp (fun o => R o i) 2 μ := lp_avg _ _ _ (hx i)
  have hg : MemLp (fun o => avg P (R o)) 2 μ := lp_avg _ _ _ hr
  have q₁ : Integrable (fun o => avg P (fun i => avg (Q i) (fun j => (X o i j)^2))) μ :=
    integrable_finset_sum _ fun i _ => (integrable_finset_sum Finset.univ
      (fun j _ => (hx i j).integrable_sq.const_mul ((Q i) j))).const_mul (P i)
  have q₂ : Integrable (fun o => avg P (fun i => (R o i)^2)) μ :=
    integrable_finset_sum _ fun i _ => (hr i).integrable_sq.const_mul (P i)
  exact ⟨hg.integrable (by norm_num),((q₁.const_mul b).sub (q₂.const_mul (a+b))).add
    (hg.integrable_sq.const_mul a)⟩

def errorMoment (μ : Measure Ω) (a b : ℝ) (X : Ω → I → J → ℝ) := (a+b)^2*∫ w, (size (X w))^3 ∂μ

/-- One entire centered Gaussian block (or any centered third-moment
array) changes the expectation by one half of its integrated curvature
times t², up to a uniform cubic error independent of the offset. -/
theorem expected_jet [Nonempty I] [Nonempty J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : I → J → ℝ) (X : Ω → I → J → ℝ)
    (hm : Measurable X) (hx : ∀ i j, MemLp (fun w => X w i j) 3 μ)
    (center : ∀ i j, (∫ w, X w i j ∂μ) = 0) (t : ℝ) :
    |(∫ w, smoothMinMax a b (fun i j => x i j+X w i j*t) ∂μ) -
      (smoothMinMax a b x+(∫ w, curvature a b x (X w) ∂μ)*t^2/2)| ≤ errorMoment μ a b X * |t|^3 := by
  let G := fun w => gradient a b x (X w)
  let C := fun w => curvature a b x (X w)
  let F := fun w => smoothMinMax a b (fun i j => x i j+X w i j*t)
  let T := fun w => smoothMinMax a b x + G w*t+C w*t^2/2
  have hx₂ i j := (hx i j).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 3)
  have hi i j := (hx i j).integrable (by norm_num)
  obtain ⟨hg,hc⟩ := jet_integrable μ a b x X hx₂
  have hT : Integrable T μ :=
    ((integrable_const _).add (hg.mul_const t)).add ((hc.mul_const (t^2)).div_const 2)
  have hF : Integrable F μ := smooth_integrable μ ha hb _ (by fun_prop) (fun i j =>
    (integrable_const _).add ((hi i j).mul_const t))
  have H (w) : |F w-T w| ≤ (a+b)^2*(size (X w))^3*|t|^3 := by
    have H := coordinate_taylor ha hb (size_nonneg (X w)) x (X w) (coord_le_size (X w)) t
    obtain ⟨e₁,e₂⟩ := minmax_jet ha hb x (X w)
    dsimp only at H e₁ e₂
    rw [e₁,e₂] at H
    simpa only [F,T,G,C,mul_zero,add_zero] using H
  have hcub := size_cube_integrable μ X hx
  have H₁ := (norm_integral_le_integral_norm (μ := μ) (fun w => F w-T w)).trans
    (integral_mono (hF.sub hT).norm (((hcub.const_mul ((a+b)^2)).mul_const (|t|^3))) H)
  rw [integral_sub hF hT] at H₁
  have hT' : (∫ w, T w ∂μ) = smoothMinMax a b x+(∫ w, C w ∂μ)*t^2/2 := by
    change (∫ w, (smoothMinMax a b x+G w*t)+C w*t^2/2 ∂μ) = _
    rw [integral_add (f := fun w => smoothMinMax a b x+G w*t)
      ((integrable_const _).add (hg.mul_const t)) ((hc.mul_const _).div_const _),
      integral_add (integrable_const _) (hg.mul_const _),integral_div,integral_mul_const,
      integral_mul_const,integral_const]
    simp [G,C,int_gradient μ a b x X hi center]
  rw [hT',integral_mul_const,integral_const_mul] at H₁
  exact H₁

theorem one_step [Nonempty I] [Nonempty J] (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : I → J → ℝ) (X : Ω → I → J → ℝ) (Y : Ξ → I → J → ℝ)
    (mx : Measurable X) (my : Measurable Y)
    (hx : ∀ i j, MemLp (fun o => X o i j) 3 μ) (hy : ∀ i j, MemLp (fun o => Y o i j) 3 ν)
    (cx : ∀ i j, (∫ o, X o i j ∂μ) = 0) (cy : ∀ i j, (∫ o, Y o i j ∂ν) = 0)
    (same : ∀ i j l, (∫ o, X o i j*X o i l ∂μ) = ∫ o, Y o i j*Y o i l ∂ν)
    (cross : ∀ i j k l, (∫ o, X o i j*X o k l ∂μ) ≤ ∫ o, Y o i j*Y o k l ∂ν) (t : ℝ) :
    (∫ o, smoothMinMax a b (fun i j => x i j+X o i j*t) ∂μ) ≤
      (∫ o, smoothMinMax a b (fun i j => x i j+Y o i j*t) ∂ν) +
        (errorMoment μ a b X+errorMoment ν a b Y)*|t|^3 := by
  have hX := (abs_le.mp (expected_jet μ ha hb x X mx hx cx t)).2
  have hY := (abs_le.mp (expected_jet ν ha hb x Y my hy cy t)).1
  have h := curvature_order (b := b) μ ν ha.le x X Y (fun i j => (hx i j).mono_exponent (by norm_num))
    (fun i j => (hy i j).mono_exponent (by norm_num)) same cross
  nlinarith only [hX,hY,mul_le_mul_of_nonneg_right h (sq_nonneg t)]

end
end GameUniqueness.Gordon
