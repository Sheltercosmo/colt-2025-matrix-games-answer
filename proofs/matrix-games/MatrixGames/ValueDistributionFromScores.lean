import MatrixGames.FixedBoardScoreCLT
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Identify the actual value CDF from the two fresh-action CDFs evaluated
at a *fixed deterministic* value. Inversion does not require a tail bound
or a projection expansion at the random equilibrium value. -/
namespace GameUniqueness.ScoreInversion
open MeasureTheory ProbabilityTheory Set Filter ActualSupport ActualDeletion Selector PoissonBridge
open scoped Topology ENNReal NNReal

theorem continuous_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν] :
    Continuous (fun y : ℝ => ν.real (Iic y)) := by
  let F := fun y : ℝ => (Iic y).indicator (fun _ => (1:ℝ))
  have I (y : ℝ) : (∫ x, F y x ∂ν) = ν.real (Iic y) :=
    integral_indicator_one measurableSet_Iic
  rw [continuous_iff_continuousAt]
  intro y
  change Tendsto _ _ _
  simp_rw [← I]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact .of_forall fun t => (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
  · exact .of_forall fun t => .of_forall fun x => by by_cases hx : x ∈ Iic t <;> simp [F,hx]
  · exact integrable_const 1
  · have hn : ∀ᵐ x ∂ν, x ≠ y := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx
    apply Tendsto.congr' (f₁ := fun _ => F y x) _ tendsto_const_nhds
    rcases lt_or_gt_of_ne hx with h|h
    · filter_upwards [lt_mem_nhds h] with t ht
      simp [F,mem_Iic,h.le,ht.le]
    · filter_upwards [gt_mem_nhds h] with t ht
      simp [F,mem_Iic,not_le.mpr h,not_le.mpr ht]

theorem gaussian_difference :
    (gaussianPair (1/4)).map (fun z => z.1-z.2) = gaussianReal 0 (1/2) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real,integral_map (by fun_prop) (by apply Measurable.aestronglyMeasurable; fun_prop)]
  let f := fun a x : ℝ => Complex.exp ((a:ℂ)*x*Complex.I)
  have he : (fun z : ℝ×ℝ => Complex.exp ((t:ℂ)*((z.1-z.2:ℝ):ℂ)*Complex.I)) =
      fun z => f t z.1*f (-t) z.2 := by
    funext z; dsimp [f]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  change (∫ z : ℝ×ℝ, Complex.exp ((t:ℂ)*((z.1-z.2:ℝ):ℂ)*Complex.I) ∂(gaussianPair (1/4))) = _
  rw [he,gaussianPair,integral_prod_mul]
  have hc (a : ℝ) : (∫ x, f a x ∂gaussianReal 0 (1/4)) = charFun (gaussianReal 0 (1/4)) a :=
    (charFun_apply_real _).symm
  rw [hc,hc,charFun_gaussianReal,charFun_gaussianReal,charFun_gaussianReal,←Complex.exp_add]
  norm_num
  congr 1
  ring

noncomputable def diffScore (μ : Measure ℝ) {n : ℕ} (z : Flat n n) : ℝ :=
  let S := stateScores n (boardState μ z)
  S.1-S.2

theorem diff_cdf_of_scores (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (scores : Tendsto (fun n : ℕ => boardScoreLaw μ (n+1)) atTop
      (𝓝 (⟨gaussianPair (1/4),inferInstance⟩ : ProbabilityMeasure (ℝ×ℝ)))) (x : ℝ) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z | diffScore μ z ≤ x})
      atTop (𝓝 ((gaussianReal 0 (1/2)).real (Iic x))) := by
  let f : ℝ×ℝ → ℝ := fun z => z.1-z.2
  have cf : Continuous f := continuous_fst.sub continuous_snd
  have L := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ scores cf
  have bd : gaussianReal 0 (1/2) (frontier (Iic x)) = 0 := by
    rw [frontier_Iic]
    exact gaussianReal_absolutelyContinuous _ (by norm_num) (measure_singleton x)
  let Q : ProbabilityMeasure (ℝ×ℝ) := ⟨gaussianPair (1/4),inferInstance⟩
  have eqn : ((ProbabilityMeasure.map Q cf.measurable.aemeasurable) : Measure ℝ) =
      gaussianReal 0 (1/2) := gaussian_difference
  rw [←eqn] at bd
  have limit := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' L bd
  have cv := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp limit
  rw [←eqn]
  apply cv.congr' (.of_forall fun n => ?_)
  have mm : Measurable (fun z : Flat (n+1) (n+1) => stateScores (n+1) (boardState μ z)) :=
    (measurable_stateScores (n+1)).comp (measurable_boardState μ (n+1))
  change ((Measure.map f (Measure.map (fun z => stateScores (n+1) (boardState μ z))
    (law μ (n+1) (n+1)))) (Iic x)).toReal = _
  rw [Measure.map_map cf.measurable mm,Measure.map_apply (cf.measurable.comp mm) measurableSet_Iic]
  rfl

theorem diff_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (x : ℝ) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z | diffScore μ z ≤ x})
      atTop (𝓝 ((gaussianReal 0 (1/2)).real (Iic x))) :=
  diff_cdf_of_scores μ (iid_fixed_score_clt μ sym) x

/-- Generic inverse comparison at a fixed level: convergence of the score CDF
and convergence in probability of the score threshold identify the value CDF. -/
theorem invert_level {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n:ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Y D B : (n:ℕ) → Ω n → ℝ) (y m : ℝ) (g : ℝ → ℝ) (hg : ContinuousAt g m)
    (order₁ : ∀ n z, Y n z ≤ y → D n z ≤ B n z)
    (order₂ : ∀ n z, y < Y n z → B n z ≤ D n z)
    (score : ∀ t, Tendsto (fun n => (P n).real {z | D n z ≤ t}) atTop (𝓝 (g t)))
    (threshold : ∀ δ > 0, Tendsto (fun n => (P n).real {z | δ ≤ |B n z-m|}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).real {z | Y n z ≤ y}) atTop (𝓝 (g m)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,Hd⟩ := Metric.continuousAt_iff.mp hg (ε/4) (by positivity)
  let δ := d/2
  have hδ : 0 < δ := half_pos hd
  have low := Hd (x := m-δ) (by rw [Real.dist_eq,show m-δ-m = -δ by ring,abs_neg,abs_of_pos hδ]; dsimp [δ]; linarith)
  have high := Hd (x := m+δ) (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hδ]; dsimp [δ]; linarith)
  filter_upwards [Metric.tendsto_nhds.mp (score (m-δ)) (ε/4) (by positivity),
    Metric.tendsto_nhds.mp (score (m+δ)) (ε/4) (by positivity),
    (threshold δ hδ).eventually_lt_const (by positivity : 0<ε/4)] with n h₁ h₂ he
  let E := {z | δ ≤ |B n z-m|}
  have a : {z | D n z ≤ m-δ} ⊆ {z | Y n z ≤ y} ∪ E := by
    intro z hz
    by_cases hb : z ∈ E
    · exact Or.inr hb
    apply Or.inl; by_contra hn
    change ¬Y n z ≤ y at hn
    change ¬δ ≤ |B n z-m| at hb
    have ho := order₂ n z (lt_of_not_ge hn)
    have h := (abs_lt.mp (lt_of_not_ge hb)).1
    exact (by change D n z ≤ m-δ at hz; linarith)
  have b : {z | Y n z ≤ y} ⊆ {z | D n z ≤ m+δ} ∪ E := by
    intro z hz
    by_cases hb : z ∈ E
    · exact Or.inr hb
    apply Or.inl
    change ¬δ ≤ |B n z-m| at hb
    have ho := order₁ n z hz
    have h := (abs_lt.mp (lt_of_not_ge hb)).2
    change D n z ≤ m+δ; linarith
  have up := (measureReal_mono (μ:=P n) b).trans (measureReal_union_le _ _)
  have lo := (measureReal_mono (μ:=P n) a).trans (measureReal_union_le _ _)
  simp only [Real.dist_eq,abs_lt] at low high h₁ h₂ ⊢
  change (P n).real E < ε/4 at he
  constructor <;> linarith

/-- Difference of the two actual passing probabilities at a proposed
scaled value y, multiplied by sqrt n. Only the independent row and column
are integrated; the two strategies still belong to the original board. -/
noncomputable def threshold (μ : Measure ℝ) {N : ℕ} (z : Flat N N) (y : ℝ) :=
  let ξ := Measure.pi fun _ : Fin N => μ
  let A := readBoard z
  Real.sqrt N*(ξ.real {r | (∑ j, r j*q A j) ≤ y/N} -
    ξ.real {s | y/N ≤ (∑ i, p A i*s i)})

noncomputable def scaledValue {N : ℕ} (z : Flat N N) := (N:ℝ)*v (readBoard z)

theorem threshold_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (z : Flat N N) :
    Monotone (threshold μ z) := by
  intro x y hxy
  have h := div_le_div_of_nonneg_right hxy (Nat.cast_nonneg N)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply sub_le_sub
  · exact measureReal_mono (fun _ hx => le_trans hx h)
  · exact measureReal_mono (fun _ hy => le_trans h hy)

theorem diff_eq_threshold (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (hn : 0<N)
    (z : Flat N N) : diffScore μ z = threshold μ z (scaledValue z) := by
  let A := readBoard z
  let ξ := Measure.pi fun _ : Fin N => μ
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hr := Real.sq_sqrt hp.le
  have hs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  dsimp only [diffScore,stateScores,boardState,ambientScore,mark,threshold,scaledValue,F,G]
  simp only [mul_div_cancel_left₀ _ hp.ne']
  change ((K A+(N:ℝ)*(ξ.real _)-N)/Real.sqrt N -
    (K A+(N:ℝ)*(ξ.real _)-N)/Real.sqrt N) = _
  field_simp [hs]
  linear_combination -(ξ.real {r | (∑ j, r j*q A j) ≤ v A}-
    ξ.real {s | v A ≤ (∑ i, p A i*s i)})*hr

/-- A local expansion at a single deterministic threshold determines the
actual game-value CDF there. In particular tightness of nV and a tail bound
on nV are not hypotheses of this reduction. -/
theorem value_cdf_of_scores_threshold (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (scores : Tendsto (fun n : ℕ => boardScoreLaw μ (n+1)) atTop
      (𝓝 (⟨gaussianPair (1/4),inferInstance⟩ : ProbabilityMeasure (ℝ×ℝ)))) (y m : ℝ)
    (local_expansion : ∀ δ > 0, Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real
        {z | δ ≤ |threshold μ z y-m|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z | scaledValue z ≤ y})
      atTop (𝓝 ((gaussianReal 0 (1/2)).real (Iic m))) := by
  letI : NoAtoms (gaussianReal 0 (1/2)) :=
    ⟨fun x => gaussianReal_absolutelyContinuous _ (by norm_num) (measure_singleton x)⟩
  apply invert_level (fun n => law μ (n+1) (n+1)) (fun _ => scaledValue) (fun _ => diffScore μ)
    (fun _ z => threshold μ z y) y m _ (continuous_cdf _).continuousAt _ _ (diff_cdf_of_scores μ scores) local_expansion
  · intro n z hz
    change diffScore μ z ≤ threshold μ z y
    rw [diff_eq_threshold μ (Nat.succ_pos _)]; exact threshold_mono μ z hz
  · intro n z hz
    change threshold μ z y ≤ diffScore μ z
    rw [diff_eq_threshold μ (Nat.succ_pos _)]; exact threshold_mono μ z hz.le

theorem value_cdf_of_threshold (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (y m : ℝ)
    (local_expansion : ∀ δ > 0, Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real
        {z | δ ≤ |threshold μ z y-m|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z | scaledValue z ≤ y})
      atTop (𝓝 ((gaussianReal 0 (1/2)).real (Iic m))) :=
  value_cdf_of_scores_threshold μ (iid_fixed_score_clt μ sym) y m local_expansion

end GameUniqueness.ScoreInversion
