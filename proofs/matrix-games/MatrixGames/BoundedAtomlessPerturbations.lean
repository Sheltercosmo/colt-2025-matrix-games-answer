import MatrixGames.WinningStrategyShape
import MatrixGames.JointLimitFromStrategyShape
import MatrixGames.AffineGameValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! A bounded atomless perturbation of each entry. The inequalities hold on every
board and for every simplex strategy simultaneously, including at atoms. -/
namespace GameUniqueness.BoundedSmoothing
open MeasureTheory ProbabilityTheory Real Set Filter ValueFromShape ActualDeletion ActualSupport
  WeightedChar ScoreInversion Residual
open scoped BigOperators Topology ENNReal

noncomputable def cell (a : ℝ) (z : ℝ × ℝ) : ℝ := z.1+a*(arctan z.2/2)

theorem cell_meas (a : ℝ) : Measurable (cell a) := by
  unfold cell
  exact measurable_fst.add (measurable_const.mul ((continuous_arctan.measurable.comp measurable_snd).div_const _))

noncomputable def smooth (μ : Measure ℝ) (a : ℝ) := (μ.prod (gaussianReal 0 1)).map (cell a)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) : IsProbabilityMeasure (smooth μ a) :=
  isProbabilityMeasure_map (cell_meas a).aemeasurable

theorem symmetric (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (a : ℝ) :
    MeasurePreserving (fun x : ℝ => -x) (smooth μ a) (smooth μ a) := by
  have hg : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨measurable_neg,?_⟩
    simpa using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))
  let mp : MeasurePreserving (cell a) (μ.prod (gaussianReal 0 1)) (smooth μ a) := ⟨cell_meas _,rfl⟩
  refine ⟨measurable_neg,?_⟩
  rw [smooth,Measure.map_map measurable_neg (cell_meas _)]
  have eqn : (fun x : ℝ => -x) ∘ cell a = cell a ∘ Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x) := by
    funext z; simp [cell,Function.comp_def]; ring
  rw [eqn]
  exact (mp.comp (sym.prod hg)).map_eq

theorem noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ} (ha : a≠0) : NoAtoms (smooth μ a) := by
  constructor
  intro y
  rw [smooth,Measure.map_apply (cell_meas _) (measurableSet_singleton y),
    Measure.prod_apply ((cell_meas a) (measurableSet_singleton y))]
  have row (x : ℝ) : gaussianReal 0 1 ((Prod.mk x) ⁻¹' ((cell a) ⁻¹' {y}))=0 := by
    have ss : ((Prod.mk x) ⁻¹' ((cell a) ⁻¹' {y})).Subsingleton := by
      intro u hu v hv
      change x+a*(arctan u/2)=y at hu
      change x+a*(arctan v/2)=y at hv
      apply arctan_injective
      have h := mul_left_cancel₀ ha (add_left_cancel (hu.trans hv.symm))
      linarith
    exact gaussianReal_absolutelyContinuous 0 (by norm_num) (ss.measure_zero volume)
  simp only [row,lintegral_zero]

theorem cell_error {a : ℝ} (ha : 0≤a) (z : ℝ×ℝ) : |cell a z-z.1|≤a := by
  have h : |arctan z.2/2|≤1 := by
    rw [abs_le]; constructor <;> linarith [neg_pi_div_two_lt_arctan z.2,arctan_lt_pi_div_two z.2,pi_lt_four]
  simpa [cell,abs_mul,abs_of_nonneg ha] using mul_le_mul_of_nonneg_left h ha

noncomputable def source (μ : Measure ℝ) (I : Type*) [Fintype I] :=
  Measure.pi (fun _ : I => μ.prod (gaussianReal 0 1))
def original {I : Type*} (z : I → ℝ × ℝ) (i : I) : ℝ := (z i).1
noncomputable def perturbed {I : Type*} (a : ℝ) (z : I → ℝ × ℝ) (i : I) : ℝ := cell a (z i)

theorem original_pres (μ : Measure ℝ) [IsProbabilityMeasure μ] (I : Type*) [Fintype I] :
    MeasurePreserving original (source μ I) (Measure.pi fun _ : I => μ) :=
  measurePreserving_pi _ _ fun _ => ⟨measurable_fst,by simp⟩
theorem perturbed_pres (μ : Measure ℝ) [IsProbabilityMeasure μ] (I : Type*) [Fintype I] (a : ℝ) :
    MeasurePreserving (perturbed a) (source μ I) (Measure.pi fun _ : I => smooth μ a) :=
  measurePreserving_pi _ _ fun _ => ⟨cell_meas _,rfl⟩

theorem value_error {N : ℕ} (hn : 0<N) {a : ℝ} (ha : 0≤a) (z : Fin N × Fin N → ℝ×ℝ) :
    |scaledValue (perturbed a z)-scaledValue (original z)|≤N*a := by
  letI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let eqn (x : Flat N N) : Selector.v (readBoard x)=boardValue hn (fun j i => x (i,j)) := by
    obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn (fun j i => x (i,j))
    exact saddle_value_unique (Selector.optimal (readBoard x)).1 (Selector.optimal (readBoard x)).2 hp hq
  rw [scaledValue,scaledValue,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg N),eqn,eqn]
  exact mul_le_mul_of_nonneg_left (boardValue_perturb hn a (fun j i => cell_error ha (z (i,j)))) (Nat.cast_nonneg _)

private theorem projection_error {I : Type*} [Fintype I] (w : I → ℝ) (hw : IsStrategy w)
    {a : ℝ} (ha : 0≤a) (z : I → ℝ×ℝ) :
    |(∑ i,w i*perturbed a z i)-(∑ i,w i*original z i)|≤a := by
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |w i*perturbed a z i-w i*original z i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i*a := Finset.sum_le_sum fun i _ => by
      rw [←mul_sub,abs_mul,abs_of_nonneg (hw.1 i)]
      exact mul_le_mul_of_nonneg_left (cell_error ha _) (hw.1 i)
    _ = _ := by rw [←Finset.sum_mul,hw.2,one_mul]

theorem cdf_sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ] {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : IsStrategy w) {a : ℝ} (ha : 0≤a) (t : ℝ) :
    (projectionLaw μ w).real (Iic (t-a)) ≤ (projectionLaw (smooth μ a) w).real (Iic t) ∧
    (projectionLaw (smooth μ a) w).real (Iic t) ≤ (projectionLaw μ w).real (Iic (t+a)) := by
  let F (z : I → ℝ) := ∑ i,w i*z i
  have fm : Measurable F := by dsimp [F]; fun_prop
  have castC (ν : Measure ℝ) [IsProbabilityMeasure ν] (g : (I→ℝ×ℝ)→I→ℝ)
      (mp : MeasurePreserving g (source μ I) (Measure.pi fun _ : I => ν)) (s : ℝ) :
      (projectionLaw ν w).real (Iic s)=(source μ I).real {z | F (g z)≤s} := by
    have h : MeasurePreserving F (Measure.pi fun _ : I => ν) (projectionLaw ν w) := ⟨fm,rfl⟩
    exact congrArg ENNReal.toReal ((h.comp mp).measure_preimage measurableSet_Iic.nullMeasurableSet).symm
  rw [castC μ _ (original_pres μ I),castC _ _ (perturbed_pres μ I a),castC μ _ (original_pres μ I)]
  haveI : IsProbabilityMeasure (source μ I) := ⟨by simp [source,Measure.pi_univ]⟩
  constructor <;> refine measureReal_mono (fun z hz => ?_)
  · have h := (abs_le.mp (projection_error w hw ha z)).2
    change F (original z)≤t-a at hz
    change F (perturbed a z)-F (original z)≤a at h
    exact show F (perturbed a z)≤t by linarith
  · have h := (abs_le.mp (projection_error w hw ha z)).1
    change F (perturbed a z)≤t at hz
    change -a≤F (perturbed a z)-F (original z) at h
    exact show F (original z)≤t+a by linarith

theorem pass_sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N)
    (w : Fin N → ℝ) (hw : IsStrategy w) {a : ℝ} (ha : 0≤a) (y : ℝ) :
    centeredPass μ w (y-N*a)≤centeredPass (smooth μ a) w y ∧
    centeredPass (smooth μ a) w y≤centeredPass μ w (y+N*a) := by
  have e := cdf_sandwich μ w hw ha (y/N)
  have hn : (N:ℝ)≠0 := by positivity
  have l : (y-N*a)/N=y/N-a := by field_simp
  have r : (y+N*a)/N=y/N+a := by field_simp; ring
  unfold centeredPass
  rw [l,r]
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right e.1 _) (sqrt_nonneg _),
    mul_le_mul_of_nonneg_left (sub_le_sub_right e.2 _) (sqrt_nonneg _)⟩

noncomputable def radius (N : ℕ) : ℝ := ((N:ℝ)⁻¹)^2

theorem radius_pos {N : ℕ} (hn : 0<N) : 0<radius N := by unfold radius; positivity

theorem scaled_radius {N : ℕ} (hn : 0<N) : (N:ℝ)*radius N=(N:ℝ)⁻¹ := by
  have hp : (N:ℝ)≠0 := by positivity
  unfold radius; field_simp; ring

theorem radius_small : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*radius (n+1)) atTop (𝓝 0) := by
  simp only [scaled_radius (Nat.succ_pos _)]
  exact tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))

structure Schedule where
  amplitude : ℕ → ℝ
  pos : ∀ {N}, 0<N → 0<amplitude N
  small : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*amplitude (n+1)) atTop (𝓝 0)

noncomputable def inverseSquare : Schedule := ⟨radius,@radius_pos,radius_small⟩

/-- The same slope works uniformly for the varying smoothed iid laws at all thresholds in
any fixed compact interval. -/
theorem compact_pass_for (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) (R ε : ℝ) (he : 0<ε) :
    ∃ η>0, ∀ᶠ n : ℕ in atTop, ∀ w : Fin (n+1) → ℝ, IsStrategy w → Close w η →
      ∀ y ∈ Icc (-R) R, |centeredPass (smooth μ (A.amplitude (n+1))) w y -
        JointGameLimit.slope ⟨_,hv.le⟩*y| < ε := by
  let k := JointGameLimit.slope ⟨_,hv.le⟩
  obtain ⟨η,hη,M,pass⟩ := JointGameLimit.compact_pass μ sym h₂ hv (R+1) (ε/2) (half_pos he)
  refine ⟨η,hη,?_⟩
  have ec := A.small.const_mul k
  simp only [mul_zero] at ec
  filter_upwards [eventually_ge_atTop M,A.small.eventually_lt_const zero_lt_one,
    Metric.tendsto_nhds.mp ec (ε/2) (half_pos he)] with n hn rd err w hw near y hy
  let d := ((n+1:ℕ):ℝ)*A.amplitude (n+1)
  have dp : 0≤d := by dsimp [d]; exact mul_nonneg (Nat.cast_nonneg _) (A.pos (Nat.succ_pos _)).le
  change d<1 at rd
  rw [Real.dist_eq,sub_zero,abs_lt] at err
  change - (ε/2)<k*d ∧ k*d<ε/2 at err
  obtain ⟨hyl,hyr⟩ := hy
  have lo := pass (n+1) (by omega) w near (y-d) ⟨by linarith,by linarith⟩
  have hi := pass (n+1) (by omega) w near (y+d) ⟨by linarith,by linarith⟩
  have s := pass_sandwich μ (Nat.succ_pos n) w hw (A.pos (Nat.succ_pos n)).le y
  change centeredPass μ w (y-d)≤_ ∧ _≤centeredPass μ w (y+d) at s
  change |centeredPass μ w (y-d)-k*(y-d)| < ε/2 at lo
  change |centeredPass μ w (y+d)-k*(y+d)| < ε/2 at hi
  rw [abs_lt,mul_sub] at lo
  rw [abs_lt,mul_add] at hi
  change |_ - k*y| < ε
  rw [abs_lt]
  constructor <;> linarith only [s.1,s.2,lo.1,hi.2,err.1,err.2]

theorem compact_pass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) (R ε : ℝ) (he : 0<ε) :
    ∃ η>0, ∀ᶠ n : ℕ in atTop, ∀ w : Fin (n+1) → ℝ, IsStrategy w → Close w η →
      ∀ y ∈ Icc (-R) R, |centeredPass (smooth μ (radius (n+1))) w y -
        JointGameLimit.slope ⟨_,hv.le⟩*y| < ε :=
  compact_pass_for inverseSquare μ sym h₂ hv R ε he

private def strictBad (n : ℕ) (η b : ℝ) : Set (Flat (n+1) (n+1)) :=
  {z | ∃ u : Fin (n+1) → ℝ, (∀ i,0≤u i) ∧ energy u=1 ∧ GaussianBridge.separated n η u ∧
    ∀ i, rowPay (readBoard z) u i < b}

private theorem open_strictBad (n : ℕ) (η b : ℝ) : IsOpen (strictBad n η b) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨u,nu,un,sp,hh⟩
  have op : IsOpen (⋂ i, {w : Flat (n+1) (n+1) | rowPay (readBoard w) u i < b}) :=
    isOpen_iInter_of_finite fun i => isOpen_lt (by unfold rowPay readBoard; fun_prop) continuous_const
  apply Filter.mem_of_superset (op.mem_nhds (mem_iInter.mpr hh))
  intro w hw
  exact ⟨u,nu,un,sp,fun i => (mem_iInter.mp hw i : w∈{z | rowPay (readBoard z) u i<b})⟩

theorem smooth_bad_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} {η b a : ℝ}
    (ha : 0≤a) (hb : 0<b) (small : ((n+1:ℕ):ℝ)*a≤b/3) :
    (law (smooth μ a) (n+1) (n+1)).real (FeasibleShape.bad n η (b/3)) ≤
      (law μ (n+1) (n+1)).real (FeasibleShape.bad n η b) := by
  let N := n+1
  let I := Fin N × Fin N
  let S := strictBad n η (2*b/3)
  have a1 : FeasibleShape.bad n η (b/3) ⊆ S := by
    rintro z ⟨u,h,hu,sep,rows⟩
    exact ⟨u,h,hu,sep,fun i => lt_of_le_of_lt (rows i) (by linarith)⟩
  have a2 : (perturbed a) ⁻¹' S ⊆ original ⁻¹' (FeasibleShape.bad n η b) := by
    rintro z ⟨u,h,hu,sep,rows⟩
    refine ⟨u,h,hu,sep,fun i => ?_⟩
    have ub (j : Fin N) : u j≤1 := by
      have e := Finset.single_le_sum (f := fun k => (u k)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      change _≤energy u at e
      exact (sq_le_sq₀ (h j) zero_le_one).1 (by simpa only [one_pow] using e.trans_eq hu)
    have bd (j : Fin N) : original z (i,j)*u j ≤ perturbed a z (i,j)*u j+a := by
      have e := (abs_le.mp (cell_error ha (z (i,j)))).1
      change -a≤perturbed a z (i,j)-original z (i,j) at e
      nlinarith only [mul_le_mul_of_nonneg_right e (h j),mul_le_mul_of_nonneg_left (ub j) ha]
    have r := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => bd j)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at r
    change rowPay (readBoard (original z)) u i≤rowPay (readBoard (perturbed a z)) u i+N*a at r
    linarith only [r,rows i,small]
  let P := source μ I
  haveI : IsProbabilityMeasure P := ⟨by simp [P,source,Measure.pi_univ]⟩
  apply (measureReal_mono (μ := law (smooth μ a) N N) a1).trans
  change (Measure.pi fun _ : I => smooth μ a).real S≤_
  rw [Measure.real,←(perturbed_pres μ I a).measure_preimage (open_strictBad n η _).measurableSet.nullMeasurableSet]
  apply (measureReal_mono (μ := P) a2).trans
  exact ENNReal.toReal_mono (measure_ne_top _ _) ((original_pres μ I).measure_preimage_le _)

theorem triangular_exclusion_for (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ] (geom : FeasibleShape.exclusion μ) :
    ∀ η>0, ∃ b>0, ∃ c>0, ∃ C>0, ∀ᶠ n : ℕ in atTop,
      (law (smooth μ (A.amplitude (n+1))) (n+1) (n+1)).real (FeasibleShape.bad n η b) ≤
      C*exp (-c*(n+1)) := by
  intro η hη
  obtain ⟨b,hb,c,hc,C,hC,rare⟩ := geom η hη
  refine ⟨b/3,by positivity,c,hc,C,hC,?_⟩
  filter_upwards [rare,A.small.eventually_le_const (by positivity : 0<b/3)] with n bd small
  exact (smooth_bad_bound μ (A.pos (Nat.succ_pos _)).le hb small).trans bd

theorem triangular_exclusion (μ : Measure ℝ) [IsProbabilityMeasure μ] (geom : FeasibleShape.exclusion μ) :
    ∀ η>0, ∃ b>0, ∃ c>0, ∃ C>0, ∀ᶠ n : ℕ in atTop,
      (law (smooth μ (radius (n+1))) (n+1) (n+1)).real (FeasibleShape.bad n η b) ≤
      C*exp (-c*(n+1)) :=
  triangular_exclusion_for inverseSquare μ geom

end GameUniqueness.BoundedSmoothing
