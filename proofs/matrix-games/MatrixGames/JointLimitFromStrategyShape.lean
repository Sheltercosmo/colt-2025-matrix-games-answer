import MatrixGames.ValueWeakConvergenceFromShape
import Mathlib.Probability.CDF

namespace GameUniqueness.JointGameLimit
open MeasureTheory ProbabilityTheory Real Filter Set ActualSupport ActualDeletion PoissonBridge ValueFromShape
open scoped NNReal ENNReal Topology BoundedContinuousFunction

noncomputable def normalizedSupport {N : ℕ} (z : Flat N N) : ℝ :=
  ((Selector.K (readBoard z):ℝ)-N/2)/sqrt ((N:ℝ)/8)

noncomputable def pairStat (N : ℕ) (σ : ℝ) (z : Flat N N) : ℝ × ℝ :=
  (normalizedSupport z, ScoreInversion.scaledValue z/σ)

theorem pairStat_measurable (N : ℕ) (σ : ℝ) : Measurable (pairStat N σ) := by
  have hm : Measurable (readBoard (R := Fin N) (C := Fin N)) := by unfold readBoard; fun_prop
  have hK : Measurable (fun z : Flat N N => (Selector.K (readBoard z):ℝ)) :=
    (Measurable.of_discrete.comp (Selector.measurable_K.comp hm))
  exact ((hK.sub_const _).div_const _).prodMk ((measurable_const.mul (Selector.measurable_v.comp hm)).div_const _)

noncomputable def pairLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) (σ : ℝ) :
    ProbabilityMeasure (ℝ×ℝ) :=
  ⟨(law μ N N).map (pairStat N σ),isProbabilityMeasure_map (pairStat_measurable N σ).aemeasurable⟩

noncomputable def slope (v : ℝ≥0) := gaussianPDFReal 0 v 0 / sqrt π

private theorem pass_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (w : Fin N → ℝ) :
    Monotone (centeredPass μ w) := by
  haveI : IsProbabilityMeasure (WeightedChar.projectionLaw μ w) := isProbabilityMeasure_map (by
    apply Measurable.aemeasurable; fun_prop)
  intro x y h
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (measureReal_mono
    (Iic_subset_Iic.mpr (div_le_div_of_nonneg_right h (Nat.cast_nonneg N)))) _) (sqrt_nonneg _)

/-- Uniformity in a compact interval of thresholds for all sufficiently close directions. -/
theorem compact_pass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0 < ∫ x : ℝ, x^2 ∂μ) (R ε : ℝ) (he : 0<ε) :
    ∃ η>0, ∃ M : ℕ, ∀ N≥M, ∀ w : Fin N → ℝ, Close w η →
      ∀ y ∈ Icc (-R) R, |centeredPass μ w y - slope ⟨_,hv.le⟩*y| < ε := by
  classical
  let a := slope ⟨_,hv.le⟩
  have hnz : (⟨_,hv.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact hv.ne' (congrArg NNReal.toReal h)
  have ha : 0<a := div_pos (gaussianPDFReal_pos _ _ _ hnz) (sqrt_pos.mpr pi_pos)
  by_contra! H
  have bad (n : ℕ) := H (1/((n:ℝ)+1)) (by positivity) (n+1)
  choose N hN w hw y hy hfail using bad
  obtain ⟨x,_,φ,inc,cv⟩ := isCompact_Icc.tendsto_subseq hy
  let d := ε/(8*a)
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨l,hl,L,left⟩ := uniform_pass μ sym h₂ hv (x-d) (ε/4) (by positivity)
  obtain ⟨r,hr,U,right⟩ := uniform_pass μ sym h₂ hv (x+d) (ε/4) (by positivity)
  have zero := tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  have gr : Tendsto (fun i => N (φ i)) atTop atTop := tendsto_atTop_mono
    (fun i => (Nat.le_succ _).trans (hN (φ i))) inc.tendsto_atTop
  obtain ⟨i,h1,h2,h3,h4⟩ := ((Metric.tendsto_nhds.mp cv d hd).and
    ((zero.eventually_lt_const (lt_min hl hr)).and ((gr.eventually_ge_atTop L).and (gr.eventually_ge_atTop U)))).exists
  rw [Real.dist_eq,Function.comp_apply,abs_lt] at h1
  have lo := left _ h3 _ ((hw (φ i)).mono (h2.le.trans (min_le_left ..)))
  have hi := right _ h4 _ ((hw (φ i)).mono (h2.le.trans (min_le_right ..)))
  have mon := pass_mono μ (w (φ i))
  have b₁ := mon (show x-d ≤ y (φ i) by linarith [h1.1])
  have b₂ := mon (show y (φ i) ≤ x+d by linarith [h1.2])
  have convertSlope (z : ℝ) : (z/sqrt π)*gaussianPDFReal 0 ⟨_,hv.le⟩ 0 = a*z := by dsimp [a,slope]; ring
  rw [convertSlope,abs_lt] at lo hi
  have ad : a*d=ε/8 := by dsimp [d]; field_simp; ring
  have hl' := mul_lt_mul_of_pos_left h1.1 ha
  have hr' := mul_lt_mul_of_pos_left h1.2 ha
  apply (not_lt_of_ge (hfail (φ i)))
  change |centeredPass μ (w (φ i)) (y (φ i))-a*y (φ i)| < ε
  rw [abs_lt]
  constructor <;> linarith [lo.1,hi.2]

noncomputable def rotate (z : ℝ×ℝ) : ℝ×ℝ := (sqrt 2*(z.1+z.2),sqrt 2*(z.1-z.2))

theorem rotate_gaussian :
    (gaussianPair (1/4)).map rotate = gaussianPair 1 := by
  let P := (gaussianPair (1/4)).map rotate
  have hm : Measurable rotate := by unfold rotate; fun_prop
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_map hm.aemeasurable
  let Q := gaussianPair 1
  haveI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (gaussianPair 1))
  have mgf (t s : ℝ) : (∫ z, Real.exp (t*z.1+s*z.2) ∂P) = ∫ z, Real.exp (t*z.1+s*z.2) ∂Q := by
    unfold P Q
    rw [integral_map hm.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
    have eqn (z : ℝ×ℝ) : t*(rotate z).1+s*(rotate z).2 =
        (sqrt 2*(t+s))*z.1+(sqrt 2*(t-s))*z.2 := by unfold rotate; ring
    simp_rw [eqn]
    rw [gaussian_pair_laplace,gaussian_pair_laplace]
    norm_num
    congr 1
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  have ip (t s : ℝ) : Integrable (fun z : ℝ×ℝ => Real.exp (t*z.1+s*z.2)) P := by
    by_contra no
    have e := mgf t s
    rw [integral_undef no,show Q=gaussianPair 1 from rfl,gaussian_pair_laplace] at e
    exact (Real.exp_ne_zero _ e.symm)
  change P = Q
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  have cv := Curtiss.weak_of_laplace (fun _ => P) Q (fun _ => ip) (gaussian_pair_laplace_integrable _)
    (fun t s => (mgf t s) ▸ tendsto_const_nhds) h
  exact tendsto_nhds_unique tendsto_const_nhds cv

private noncomputable def center {N : ℕ} (z : Flat N N) :=
  ((Selector.K (readBoard z):ℝ)-N/2)/sqrt N

private theorem score_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {N : ℕ} (hn : 0<N) (z : Flat N N) :
    let Y := ScoreInversion.scaledValue z
    let S := scoreMap μ N z
    S.1 = center z + centeredPass μ (Selector.q (readBoard z)) Y ∧
    S.2 = center z + centeredPass μ (Selector.p (readBoard z)) (-Y) := by
  let A := readBoard z
  let W := (Measure.pi fun _ : Fin N => μ)
  let Y := ScoreInversion.scaledValue z
  have hp : 0<(N:ℝ) := by exact_mod_cast hn
  have hs := sqrt_pos.mpr hp
  have hq : (WeightedChar.projectionLaw μ (Selector.q A)).real (Iic (Y/N)) =
      (Selector.F W A:ℝ) := by
    unfold WeightedChar.projectionLaw Measure.real
    change ((Measure.map _ W) _).toReal = (W _).toReal
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 2
    ext w
    change (∑ i, Selector.q A i*w i) ≤ (N:ℝ)*Selector.v A/N ↔ _
    rw [mul_div_cancel_left₀ _ hp.ne']
    simp [mul_comm]
  have first : (scoreMap μ N z).1 = center z + centeredPass μ (Selector.q A) Y := by
    unfold centeredPass
    rw [hq]
    change ((Selector.K A:ℝ)+N*(Selector.F W A:ℝ)-N)/sqrt N =
      ((Selector.K A:ℝ)-N/2)/sqrt N + sqrt N*(_-1/2)
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt hp.le,congrArg (fun u : ℝ => u*(Selector.F W A:ℝ)) (Real.sq_sqrt hp.le)]
  refine ⟨first,?_⟩
  have h := ScoreInversion.diff_eq_threshold μ hn z
  rw [ValueFromShape.threshold_eq μ sym] at h
  change (scoreMap μ N z).1-(scoreMap μ N z).2 =
    centeredPass μ (Selector.q A) Y - centeredPass μ (Selector.p A) (-Y) at h
  linarith only [first,h]

noncomputable def adjust (z : ℝ×ℝ) : ℝ×ℝ := (z.1,π/2*z.2)
noncomputable def decode := adjust ∘ rotate
theorem continuous_decode : Continuous decode := by unfold decode adjust rotate; fun_prop

noncomputable def target : ProbabilityMeasure (ℝ×ℝ) :=
  ⟨(gaussianReal 0 1).prod (targetValueLaw:Measure ℝ),inferInstance⟩

theorem decode_gaussian : (gaussianPair (1/4)).map decode = target.toMeasure := by
  rw [decode,← Measure.map_map (by unfold adjust; fun_prop) (by unfold rotate; fun_prop),rotate_gaussian]
  have eqn := Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1) measurable_id (measurable_const_mul (π/2))
  rw [Measure.map_id] at eqn
  exact eqn.symm

private theorem slope_identity (σ : ℝ) (hs : 0<σ) :
    π * sqrt 2 * slope ⟨σ^2,sq_nonneg _⟩ = 1/σ := by
  simp [slope,gaussianPDFReal,Real.sqrt_mul (by positivity : (0:ℝ)≤2*π),Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq hs.le]
  field_simp
  linear_combination -sqrt 2*σ*(Real.sq_sqrt Real.pi_pos.le)

private theorem normalize_center {N : ℕ} (hn : 0<N) (z : Flat N N) :
    normalizedSupport z = sqrt 2*(center z+center z) := by
  have hp : 0<(N:ℝ) := by exact_mod_cast hn
  have rt : sqrt 8 = 2*sqrt 2 := by
    rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num)]; norm_num
  simp only [normalizedSupport,center,sqrt_div hp.le,rt]
  field_simp
  ring

theorem approximate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {N : ℕ} (hn : 0<N) (z : Flat N N)
    (σ : ℝ) (hσ : 0<σ) (err : ℝ)
    (good : let y := ScoreInversion.scaledValue z
            let a := slope ⟨σ^2,sq_nonneg _⟩
            |centeredPass μ (Selector.q (readBoard z)) y - a*y| ≤ err ∧
            |centeredPass μ (Selector.p (readBoard z)) (-y) - a*(-y)| ≤ err) :
    dist (decode (scoreMap μ N z)) (pairStat N σ z) ≤ (2+π)*sqrt 2*err := by
  let y := ScoreInversion.scaledValue z
  let a := slope ⟨σ^2,sq_nonneg _⟩
  let f := centeredPass μ (Selector.q (readBoard z)) y
  let g := centeredPass μ (Selector.p (readBoard z)) (-y)
  change |f-a*y| ≤ err ∧ |g-a*(-y)| ≤ err at good
  have b₁ := abs_le.mp good.1
  have b₂ := abs_le.mp good.2
  have herr : 0≤err := (abs_nonneg _).trans good.1
  have hs : 0≤sqrt 2 := sqrt_nonneg _
  have k₁ : |f+g| ≤ 2*err := abs_le.mpr ⟨by linarith [b₁.1,b₂.1],by linarith [b₁.2,b₂.2]⟩
  have k₂ : |f-g-2*a*y| ≤ 2*err := abs_le.mpr ⟨by linarith [b₁.1,b₂.2],by linarith [b₁.2,b₂.1]⟩
  have yy : π*sqrt 2*a*y = y/σ := by rw [show π*sqrt 2*a=1/σ from slope_identity σ hσ]; ring
  obtain ⟨F,G⟩ := score_eq μ sym hn z
  change (scoreMap μ N z).1 = center z+f at F
  change (scoreMap μ N z).2 = center z+g at G
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  change |sqrt 2*(_+_)-normalizedSupport z| ≤ _ ∧ |π/2*(sqrt 2*(_-_))-y/σ| ≤ _
  rw [F,G,normalize_center hn,←yy]
  rw [show sqrt 2*(center z+f+(center z+g))-sqrt 2*(center z+center z)=sqrt 2*(f+g) by ring,
    show π/2*(sqrt 2*(center z+f-(center z+g)))-π*sqrt 2*a*y = (π/2*sqrt 2)*(f-g-2*a*y) by ring]
  rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg (by positivity : 0≤π/2*sqrt 2)]
  constructor
  · exact (mul_le_mul_of_nonneg_left k₁ hs).trans (by nlinarith [mul_nonneg (mul_nonneg pi_pos.le hs) herr])
  · exact (mul_le_mul_of_nonneg_left k₂ (by positivity)).trans (by nlinarith [mul_nonneg hs herr])

/-- Tightness of the genuine, unscaled-in-volatility value statistic. -/
theorem value_tight (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0 < ∫ x : ℝ, x^2 ∂μ) (hd : (AtomicBridge.atomMass μ).toReal < 1)
    (shape : ShapeInProbability μ) (δ : ℝ) (hδ : 0<δ) :
    ∃ R>0, ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real
        {z | R < |ScoreInversion.scaledValue z|} < δ := by
  let ν := gaussianReal 0 ⟨π^2*(∫ x : ℝ, x^2 ∂μ)/4,by positivity⟩
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atBot (μ:=ν)).eventually_lt_const (show 0<δ/4 by positivity)).exists
  obtain ⟨t,ht⟩ := ((tendsto_cdf_atTop (μ:=ν)).eventually_const_lt (show 1-δ/4<1 by linarith)).exists
  rw [cdf_eq_real] at hb ht
  let R := |b|+|t|+1
  refine ⟨R,by dsimp [R]; positivity,?_⟩
  have low := (value_gaussian_cdf μ sym h₂ hv hd shape b).eventually_lt_const (show ν.real (Iic b)<δ/2 by linarith)
  have hi := (value_gaussian_cdf μ sym h₂ hv hd shape t).eventually_const_lt (show 1-δ/2<ν.real (Iic t) by linarith)
  filter_upwards [low,hi] with n l u
  let N := n+1
  let P := law μ N N
  haveI : IsProbabilityMeasure P := by dsimp [P,law]; infer_instance
  let f := @ScoreInversion.scaledValue N
  have mf : Measurable f := measurable_const.mul (Selector.measurable_v.comp (by unfold readBoard; fun_prop))
  have inc : {z | R < |f z|} ⊆ {z | f z≤b} ∪ {z | f z≤t}ᶜ := by
    intro z hz
    change R < |f z| at hz
    rcases lt_abs.mp hz with h|h
    · right; change ¬f z≤t; dsimp [R] at h; linarith [le_abs_self t,abs_nonneg b]
    · left; change f z ≤ b; dsimp [R] at h; linarith [neg_abs_le b,abs_nonneg t]
  have bound := (measureReal_mono (μ:=P) inc).trans (measureReal_union_le _ _)
  rw [measureReal_compl (measurableSet_le mf measurable_const),measureReal_univ_eq_one] at bound
  change P.real {z | f z≤b} < δ/2 at l
  change 1-δ/2 < P.real {z | f z≤t} at u
  exact bound.trans_lt (by linarith)

theorem approximate_in_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : ∫ x : ℝ, x^2 ∂μ = σ^2)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (shape : ShapeInProbability μ)
    (ε δ : ℝ) (he : 0<ε) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, let N := n+1
      (law μ N N).real {z | ε < dist (decode (scoreMap μ N z)) (pairStat N σ z)} ≤ δ := by
  have hv : 0 < ∫ x : ℝ, x^2 ∂μ := var.symm ▸ sq_pos_of_pos hσ
  obtain ⟨R,hr,tr⟩ := value_tight μ sym h₂ hv hd shape (δ/2) (half_pos hδ)
  let c := (2+π)*sqrt 2
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨η,hη,M,good⟩ := compact_pass μ sym h₂ hv R (ε/c) (div_pos he hc)
  have bad := (shape η hη).eventually_lt_const (half_pos hδ)
  filter_upwards [tr,bad,eventually_ge_atTop M] with n ht hb hn
  let N := n+1
  let P := law μ N N
  haveI : IsProbabilityMeasure P := by dsimp [P,law]; infer_instance
  let Y := @ScoreInversion.scaledValue N
  let E := {z : Flat N N | ¬(Close (Selector.q (readBoard z)) η ∧ Close (Selector.p (readBoard z)) η)}
  have inc : {z | ε < dist (decode (scoreMap μ N z)) (pairStat N σ z)} ⊆
      {z | R < |Y z|} ∪ E := by
    intro z h
    by_contra hnot
    have sm : |Y z|≤R := le_of_not_gt (fun h => hnot (Or.inl h))
    have both : Close (Selector.q (readBoard z)) η ∧ Close (Selector.p (readBoard z)) η :=
      Classical.byContradiction fun h => hnot (Or.inr h)
    have q := good N (by dsimp [N]; omega) _ both.1 (Y z) (abs_le.mp sm)
    have p := good N (by dsimp [N]; omega) _ both.2 (-(Y z)) (abs_le.mp (by rwa [abs_neg]))
    have vv : (⟨_,hv.le⟩ : ℝ≥0) = ⟨σ^2,sq_nonneg _⟩ := NNReal.eq var
    rw [vv] at q p
    have exactBd := approximate sym (Nat.succ_pos n) z σ hσ (ε/c) ⟨q.le,p.le⟩
    change ε < _ at h
    apply not_lt_of_ge (exactBd.trans_eq ?_) h
    change c*(ε/c)=ε
    field_simp
  exact ((measureReal_mono (μ:=P) inc).trans (measureReal_union_le _ _)).trans
    ((add_le_add ht.le hb.le).trans_eq (by ring))

/-- Joint fixed-board support/value CLT, with product limit and original
payoff units. Shape is only a property of the two simplex directions. -/
theorem joint_of_shape (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : ∫ x : ℝ, x^2 ∂μ = σ^2)
    (hd : (AtomicBridge.atomMass μ).toReal < 1) (shape : ShapeInProbability μ) :
    Tendsto (fun n : ℕ => pairLaw μ (n+1) σ) atTop (𝓝 target) := by
  let Q : ProbabilityMeasure (ℝ×ℝ) := ⟨gaussianPair (1/4),inferInstance⟩
  let L := fun n : ℕ => (boardScoreLaw μ (n+1)).map continuous_decode.measurable.aemeasurable
  have base := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (fun n : ℕ => boardScoreLaw μ (n+1)) Q
    (MixedGeneral.fixed_scores μ sym hd) continuous_decode
  have eqn : Q.map continuous_decode.measurable.aemeasurable = target := by
    apply Subtype.ext
    exact decode_gaussian
  rw [eqn] at base
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := ℝ×ℝ)
  apply e.symm.continuous.continuousAt.tendsto.comp ((e.continuous.continuousAt.tendsto.comp base).congr_dist ?_)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [approximate_in_probability μ sym h₂ σ hσ var hd shape (ε/2) (ε/2) (half_pos he) (half_pos he)] with n h
  let N := n+1
  let P := law μ N N
  haveI : IsProbabilityMeasure P := by dsimp [P,law]; infer_instance
  have pm : MeasurePreserving (scoreMap μ N) P (boardScoreLaw μ N).toMeasure := ⟨scoreMap_meas _ _,rfl⟩
  have m : MeasurePreserving decode (boardScoreLaw μ N).toMeasure (L n).toMeasure := ⟨continuous_decode.measurable,rfl⟩
  have q : MeasurePreserving (pairStat N σ) P (pairLaw μ N σ).toMeasure := ⟨pairStat_measurable ..,rfl⟩
  have bd := levy_coupling P (m.comp pm) q (ε/2) (ε/2) (half_pos he).le (half_pos he).le h
  rw [max_self] at bd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact bd.trans_lt (half_lt_self he)

end GameUniqueness.JointGameLimit
