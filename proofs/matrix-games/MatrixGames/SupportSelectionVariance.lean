import MatrixGames.JointLimitsForAllAtomicMasses
import Mathlib.MeasureTheory.Function.L2Space

/-! Stability of the support-variance limit under an arbitrary measurable
selection of an attained support size on either optimal face. -/
namespace GameUniqueness.SelectionVariance
open MeasureTheory ProbabilityTheory Set Filter Real ActualDeletion ActualSupport Selector
  BothSupportFluctuations SupportRange PerturbedSupportEnvelope
open scoped Topology InnerProductSpace

private theorem norm_center {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hx : MemLp X 2 P) :
    ‖(hx.sub (memLp_const (∫ z,X z ∂P))).toLp (fun z => X z-∫ y,X y ∂P)‖=sqrt (variance X P) := by
  let h := hx.sub (memLp_const (∫ z,X z ∂P))
  let v := h.toLp (fun z => X z-∫ y,X y ∂P)
  have e : ‖v‖^2=variance X P := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def,variance_eq_integral hx.aestronglyMeasurable.aemeasurable]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with z hz
    change v z=X z-∫ y,X y ∂P at hz
    simp only [hz,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [←e,Real.sqrt_sq (norm_nonneg v)]

private theorem sd_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    |sqrt (variance X P)-sqrt (variance Y P)| ≤ sqrt (∫ z,(X z-Y z)^2 ∂P) := by
  let cx := hx.sub (memLp_const (∫ z,X z ∂P))
  let cy := hy.sub (memLp_const (∫ z,Y z ∂P))
  let d := hx.sub hy
  let cd := d.sub (memLp_const (∫ z,(X z-Y z) ∂P))
  have eqn : cx.toLp _ - cy.toLp _=cd.toLp _ := by
    rw [←MemLp.toLp_sub]
    apply MemLp.toLp_congr
    apply ae_of_all; intro z
    change (X z-∫ v,X v ∂P)-(Y z-∫ v,Y v ∂P)=(X z-Y z)-∫ v,(X v-Y v) ∂P
    rw [integral_sub (hx.integrable one_le_two) (hy.integrable one_le_two)]; ring
  have ineq := abs_norm_sub_norm_le (cx.toLp _) (cy.toLp _)
  rw [eqn] at ineq
  have idd : ‖cd.toLp _‖=sqrt (variance (X-Y) P) := norm_center P d
  have xx : ‖cx.toLp _‖=sqrt (variance X P) := norm_center P hx
  have yy : ‖cy.toLp _‖=sqrt (variance Y P) := norm_center P hy
  rw [idd,xx,yy] at ineq
  exact ineq.trans (sqrt_le_sqrt (variance_le_expectation_sq d.aestronglyMeasurable))

private theorem difference {n : ℕ} (x : Selection n) (z : Flat (n+1) (n+1)) (D : ℕ)
    (hz : z∈good (n+1) D) :
    |(x.size z:ℝ)-K (readBoard z)| ≤ 2*(D:ℝ) := by
  have h := optimal (readBoard z)
  have occ : occurs z (K (readBoard z)) := ⟨_,_,_,h.1,h.2,Or.inl rfl⟩
  have a := mem_interval occ
  have b := mem_interval (x.attained z)
  have w := width_of_surplus z D _ _ _ h.1 h.2 hz.1 hz.2
  apply abs_le.mpr
  constructor
  · have e : K (readBoard z)≤ x.size z+2*D := (a.2.trans w).trans (Nat.add_le_add_right b.1 _)
    have : (K (readBoard z):ℝ)≤ x.size z+2*(D:ℝ) := by exact_mod_cast e
    linarith
  · have e : x.size z≤ K (readBoard z)+2*D := (b.2.trans w).trans (Nat.add_le_add_right a.1 _)
    have : (x.size z:ℝ)≤ K (readBoard z)+2*(D:ℝ) := by exact_mod_cast e
    linarith

private theorem second {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : Selection n)
    (D : ℕ) : let N:=n+1; let P:=law μ N N
    (∫ z, ((x.size z:ℝ)-K (readBoard z))^2 ∂P) ≤ (2*(D:ℝ))^2+(N:ℝ)^2*P.real (good N D)ᶜ := by
  intro N P
  let B := toMeasurable P (good N D)ᶜ
  have bm : MeasurableSet B := measurableSet_toMeasurable _ _
  have dom (z) : ((x.size z:ℝ)-K (readBoard z))^2 ≤ (2*(D:ℝ))^2 + B.indicator (fun _ => (N:ℝ)^2) z := by
    rw [←sq_abs]
    by_cases h : z∈B
    · rw [indicator_of_mem h]
      have u : (x.size z:ℝ)≤N := by exact_mod_cast size_le (x.attained z)
      have v : (K (readBoard z):ℝ)≤N := by exact_mod_cast (show K (readBoard z)≤N by
        simpa [K] using Finset.card_le_univ (support (p (readBoard z))))
      have a : |(x.size z:ℝ)-K (readBoard z)|≤N := abs_le.mpr
        ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (x.size z)],by linarith [Nat.cast_nonneg (α:=ℝ) (K (readBoard z))]⟩
      exact (pow_le_pow_left₀ (abs_nonneg _) a 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [indicator_of_not_mem h,add_zero]
      exact pow_le_pow_left₀ (abs_nonneg _) (difference x z D (Classical.byContradiction
        fun H => h (subset_toMeasurable _ _ H))) 2
  have bi := (integrable_const (μ:=P) ((N:ℝ)^2)).indicator bm
  have bnd := integral_mono_of_nonneg (μ:=P) (.of_forall fun z => sq_nonneg _)
    ((integrable_const ((2*(D:ℝ))^2)).add bi) (.of_forall dom)
  change (∫ z, ((x.size z:ℝ)-K (readBoard z))^2 ∂P) ≤ _ at bnd
  simp only [Pi.add_apply,integral_add (integrable_const _) bi,integral_const,measureReal_univ_eq_one,
    one_smul,integral_indicator_const _ bm,smul_eq_mul] at bnd
  have id : P.real B=P.real (good N D)ᶜ := by simp [B,measureReal_def]
  rw [id,mul_comm (P.real _) _] at bnd
  simpa only [one_mul] using bnd


/-- Every measurable choice of attained support cardinality has the
same variance asymptotics, including the extremes over both players. -/
theorem selection_variance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) (x : (n : ℕ) → Selection n) :
    Tendsto (fun n : ℕ => variance (fun z => ((x n).size z:ℝ)) (law μ (n+1) (n+1))/(n+1:ℕ))
      atTop (𝓝 (1/8)) := by
  obtain ⟨D,C,hC,c,hc,bad⟩ := UnconditionalAtomicLimits.fixed_surplus μ sym h₂ σ hσ var
  let P := fun n : ℕ => law μ (n+1) (n+1)
  let X := fun n z => ((x n).size z:ℝ)
  let Y := fun (n : ℕ) (z : Flat (n+1) (n+1)) => (K (readBoard z):ℝ)
  let e := fun n : ℕ => (∫ z,(X n z-Y n z)^2 ∂P n)/(n+1:ℕ)
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have t1 := tendsto_const_nhds (x:=(2*(D:ℝ))^2) |>.div_atTop grow
  have t2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp grow).const_mul C
  have small : Tendsto e atTop (𝓝 0) := by
    have van : Tendsto (fun n : ℕ => (2*(D:ℝ))^2/(n+1:ℕ)+C*(((n+1:ℕ):ℝ)*exp (-c*(n+1:ℕ))))
        atTop (𝓝 0) := by simpa only [Function.comp_def,rpow_one,mul_zero,add_zero] using t1.add t2
    refine squeeze_zero' (Eventually.of_forall (fun n => div_nonneg (integral_nonneg fun z => sq_nonneg _) (Nat.cast_nonneg _))) ?_ van
    refine Eventually.of_forall fun n => ?_
    let N := n+1
    have hn : (0:ℝ)<N := by dsimp [N]; positivity
    have bd := (second μ (x n) D).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (bad n) (sq_nonneg (N:ℝ))) _)
    apply (div_le_div_of_nonneg_right bd hn.le).trans_eq
    change ((2*(D:ℝ))^2+(N:ℝ)^2*(C*exp (-c*N)))/N =
      (2*D)^2/N+C*((N:ℝ)*exp (-c*N))
    field_simp [ne_of_gt hn]; ring
  have can : Tendsto (fun n : ℕ => sqrt (variance (Y n) (P n)/(n+1:ℕ))) atTop
      (𝓝 (sqrt (1/8))) := continuous_sqrt.continuousAt.tendsto.comp
        (UnconditionalAtomicLimits.limits μ sym h₂ σ hσ var).support_variance
  have errors (n) : |sqrt (variance (X n) (P n)/(n+1:ℕ))-sqrt (variance (Y n) (P n)/(n+1:ℕ))| ≤ sqrt (e n) := by
    have mx : Measurable (X n) := Measurable.of_discrete.comp (x n).measurable
    have my : Measurable (Y n) := Measurable.of_discrete.comp
      (measurable_K.comp (by unfold readBoard; fun_prop))
    have xlp : MemLp (X n) 2 (P n) := MemLp.of_bound mx.aestronglyMeasurable (n+1:ℕ) (.of_forall fun z => by
      change ‖((x n).size z:ℝ)‖≤(n+1:ℕ)
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast size_le ((x n).attained z))
    have ylp : MemLp (Y n) 2 (P n) := MemLp.of_bound my.aestronglyMeasurable (n+1:ℕ) (.of_forall fun z => by
      change ‖(K (readBoard z):ℝ)‖≤(n+1:ℕ)
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (show K (readBoard z)≤n+1 by simpa [K] using Finset.card_le_univ (support (p (readBoard z)))))
    dsimp only [e]
    rw [sqrt_div (variance_nonneg ..),sqrt_div (variance_nonneg ..),sqrt_div (integral_nonneg fun z => sq_nonneg _),
      ←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (sd_error (P n) xlp ylp) (sqrt_nonneg _)
  have sc : Tendsto (fun n => sqrt (variance (X n) (P n)/(n+1:ℕ))) atTop (𝓝 (sqrt (1/8))) := by
    apply can.congr_dist
    apply squeeze_zero' (.of_forall (fun _ => dist_nonneg)) _
      (by simpa only [sqrt_zero] using continuous_sqrt.continuousAt.tendsto.comp small)
    exact .of_forall fun n => by simpa only [Real.dist_eq,abs_sub_comm] using errors n
  simpa only [sq_sqrt (div_nonneg (variance_nonneg ..) (Nat.cast_nonneg _)),
    sq_sqrt (by norm_num : (0:ℝ)≤1/8)] using sc.pow 2

end GameUniqueness.SelectionVariance
