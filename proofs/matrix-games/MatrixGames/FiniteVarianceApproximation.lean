import MatrixGames.SubgaussianPayoffBounds
import MatrixGames.ResidualMatrixNormBounds
import MatrixGames.HeavyCoordinateAuxiliaryLaw
import MatrixGames.MaskedMinimaxGain

/-! Truncation, variance normalization and square iid board coupling for
a fixed symmetric, standardized, finite-variance entry distribution. -/
namespace GameUniqueness.FiniteVarianceApproximation
open MeasureTheory Filter ProbabilityTheory Real Set Residual Shape
open scoped Topology ENNReal NNReal BigOperators

noncomputable def cut (R : ℕ) (x : ℝ) : ℝ := if |x|≤R then x else 0
noncomputable def scale (μ : Measure ℝ) (R : ℕ) : ℝ := sqrt (∫ x, (cut R x)^2 ∂μ)
noncomputable def standard (μ : Measure ℝ) (R : ℕ) (x : ℝ) : ℝ := cut R x / scale μ R
noncomputable def approxLaw (μ : Measure ℝ) (R : ℕ) : Measure ℝ := μ.map (standard μ R)
noncomputable def residual (μ : Measure ℝ) (R : ℕ) (x : ℝ) := x-standard μ R x
noncomputable def residualLaw (μ : Measure ℝ) (R : ℕ) := μ.map (residual μ R)

theorem cut_measurable (R : ℕ) : Measurable (cut R) :=
  Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id measurable_const
theorem standard_measurable (μ : Measure ℝ) (R : ℕ) : Measurable (standard μ R) :=
  (cut_measurable R).div_const _
theorem residual_measurable (μ : Measure ℝ) (R : ℕ) : Measurable (residual μ R) :=
  measurable_id.sub (standard_measurable μ R)

instance approxProbability (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℕ) :
    IsProbabilityMeasure (approxLaw μ R) := isProbabilityMeasure_map (standard_measurable μ R).aemeasurable
instance residualProbability (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℕ) :
    IsProbabilityMeasure (residualLaw μ R) := isProbabilityMeasure_map (residual_measurable μ R).aemeasurable

theorem cut_bound (R : ℕ) (x : ℝ) : |cut R x|≤R := by
  unfold cut; split_ifs with h
  · exact h
  · simp

private theorem cut_sq_int (μ : Measure ℝ) (h₂ : Integrable (fun x : ℝ => x^2) μ) (R : ℕ) :
    Integrable (fun x => (cut R x)^2) μ := by
  apply h₂.mono' ((cut_measurable R).pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro x; simp only [Real.norm_eq_abs,abs_sq]
  unfold cut; split_ifs <;> simp [sq_nonneg]

theorem scale_tendsto (μ : Measure ℝ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (unit : ∫ x : ℝ, x^2 ∂μ=1) : Tendsto (scale μ) atTop (𝓝 1) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun R x => (cut R x)^2) (f := fun x : ℝ => x^2) (fun x : ℝ => x^2)
    (fun R => (cut_sq_int μ h₂ R).aestronglyMeasurable) h₂
    (fun R => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_sq]
      unfold cut; split_ifs <;> simp [sq_nonneg])
    (ae_of_all _ fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |x|] with R h
      simp [cut,h])
  simpa only [scale,unit,sqrt_one] using h.sqrt

private theorem symm_map (μ : Measure ℝ) (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (f : ℝ → ℝ) (hm : Measurable f) (odd : ∀ x, f (-x)= -f x) :
    MeasurePreserving (fun x : ℝ => -x) (μ.map f) (μ.map f) := by
  refine ⟨measurable_neg,?_⟩
  rw [Measure.map_map measurable_neg hm]
  have e : (fun x : ℝ => -x) ∘ f = f ∘ (fun x : ℝ => -x) := funext fun x => (odd x).symm
  rw [e,←Measure.map_map hm measurable_neg,sym.map_eq]

private theorem standard_odd (μ : Measure ℝ) (R : ℕ) (x : ℝ) : standard μ R (-x)= -standard μ R x := by
  unfold standard cut; simp only [abs_neg]; split_ifs <;> ring

theorem approx_symmetric (μ : Measure ℝ) (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (R : ℕ) :
    MeasurePreserving (fun x : ℝ => -x) (approxLaw μ R) (approxLaw μ R) :=
  symm_map μ sym _ (standard_measurable μ R) (standard_odd μ R)

theorem residual_symmetric (μ : Measure ℝ) (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (R : ℕ) :
    MeasurePreserving (fun x : ℝ => -x) (residualLaw μ R) (residualLaw μ R) :=
  symm_map μ sym _ (residual_measurable μ R) (fun x => by unfold residual; rw [standard_odd]; ring)

theorem approx_bounded (μ : Measure ℝ) (R : ℕ) :
    ∀ᵐ x ∂approxLaw μ R, |x| ≤ (R:ℝ)/scale μ R := by
  apply (ae_map_iff (standard_measurable μ R).aemeasurable (measurableSet_le measurable_id.abs measurable_const)).mpr
  exact ae_of_all _ fun x => by
    change |standard μ R x| ≤ _
    rw [standard,abs_div,abs_of_nonneg (show 0≤scale μ R from sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (cut_bound R x) (sqrt_nonneg _)

theorem standardized (μ : Measure ℝ) (R : ℕ) (hr : 0<scale μ R) :
    ∫ x : ℝ, x^2 ∂approxLaw μ R=1 := by
  rw [approxLaw,integral_map (f := fun x : ℝ => x^2) (standard_measurable μ R).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable]
  simp_rw [standard,div_pow,integral_div]
  have hs : (scale μ R)^2=∫ x, (cut R x)^2 ∂μ := sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [←hs,div_self (pow_ne_zero 2 hr.ne')]

theorem residual_second_integrable (μ : Measure ℝ) (h₂ : Integrable (fun x : ℝ => x^2) μ) (R : ℕ) :
    Integrable (fun x : ℝ => x^2) (residualLaw μ R) := by
  rw [residualLaw,integrable_map_measure (g := fun x : ℝ => x^2) (measurable_id.pow_const 2).aestronglyMeasurable
    (residual_measurable μ R).aemeasurable]
  have hX : MemLp id 2 μ := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h₂
  have hY : MemLp (standard μ R) 2 μ := by
    apply (memLp_two_iff_integrable_sq (standard_measurable μ R).aestronglyMeasurable).mpr
    simpa only [standard,div_pow] using (cut_sq_int μ h₂ R).div_const ((scale μ R)^2)
  exact (hX.sub hY).integrable_sq

theorem residual_second (μ : Measure ℝ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (unit : ∫ x : ℝ, x^2 ∂μ=1) (R : ℕ) (hr : 0<scale μ R) :
    ∫ x : ℝ, x^2 ∂residualLaw μ R = 2-2*scale μ R := by
  let s := scale μ R
  let c := fun x => (cut R x)^2
  have hc : Integrable c μ := cut_sq_int μ h₂ R
  have hs : s^2=∫ x, c x ∂μ := sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have eqn (x : ℝ) : (residual μ R x)^2=x^2+(1/s^2-2/s)*c x := by
    change (x-cut R x/s)^2=_
    dsimp only [c,cut]
    split_ifs
    all_goals field_simp [show s≠0 from hr.ne']
    all_goals ring
  rw [residualLaw,integral_map (f := fun x : ℝ => x^2) (residual_measurable μ R).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable]
  simp_rw [eqn]
  rw [integral_add h₂ (hc.const_mul _),integral_const_mul,unit,←hs]
  change 1+(1/s^2-2/s)*s^2=2-2*s
  field_simp [show s≠0 from hr.ne']; ring

theorem residual_tendsto (μ : Measure ℝ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (unit : ∫ x : ℝ, x^2 ∂μ=1) :
    Tendsto (fun R : ℕ => ∫ x : ℝ, x^2 ∂residualLaw μ R) atTop (𝓝 0) := by
  have h := scale_tendsto μ h₂ unit
  have h' : Tendsto (fun R => 2-2*scale μ R) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := (2:ℝ))).sub (h.const_mul 2) using 1; norm_num
  apply h'.congr'
  filter_upwards [h.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with R hr
  exact (residual_second μ h₂ unit R hr).symm

theorem actual_error_tendsto (μ : Measure ℝ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (unit : ∫ x : ℝ, x^2 ∂μ=1) :
    Tendsto (fun R : ℕ => ∫ x, |x-standard μ R x|^2 ∂μ) atTop (𝓝 0) := by
  have h := residual_tendsto μ h₂ unit
  refine h.congr' (.of_forall fun R => ?_)
  rw [residualLaw,integral_map (f := fun x : ℝ => x^2) (residual_measurable μ R).aemeasurable
    (measurable_id.pow_const 2).aestronglyMeasurable]
  simp only [residual,sq_abs]

theorem approx_proxy (μ : Measure ℝ) [IsProbabilityMeasure μ] (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (R : ℕ) : ∃ b : ℝ≥0, 0<b ∧ HasSubgaussianMGF id b (approxLaw μ R) := by
  let M := (R:ℝ)/scale μ R
  have hM : 0≤M := div_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _)
  let B : ℝ≥0 := ⟨1+M,by linarith⟩
  have hp : 0<B := by change 0<1+M; linarith
  refine ⟨B^2,pow_pos hp _,PayoffLaws.bounded_proxy _ (approx_symmetric μ sym R) B hp ?_⟩
  filter_upwards [approx_bounded μ R] with x hx
  exact hx.trans (by change M≤1+M; linarith)

private theorem pull_integral {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} {f : Ω → Γ} (mp : MeasurePreserving f P Q)
    (g : Γ → ℝ) (mg : Measurable g) : (∫ z, g (f z) ∂P) = ∫ y, g y ∂Q := by
  rw [←mp.map_eq,integral_map (f := g) mp.measurable.aemeasurable mg.aestronglyMeasurable]

/-- The entries in a cell can be arbitrarily coupled. All cells use the same
pair law independently. The estimate holds for any fixed set of directions,
including one with a specified set of heavy columns, uniformly in D. -/
theorem coupled_worstLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (μ ν ξ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (hX : MeasurePreserving X P μ) (hY : MeasurePreserving Y P ν)
    (hΔ : MeasurePreserving (fun x => X x-Y x) P ξ)
    (hL : MemLp id 2 ξ) (center : (∫ x : ℝ, x ∂ξ)=0) {τ : ℝ} (ht : 0≤τ)
    (var : (∫ x : ℝ, x^2 ∂ξ)≤τ^2) (N : ℕ) (S : Set (Fin N → ℝ))
    (hne : S.Nonempty) (hu : ∀ x∈S, energy x≤1) {D : ℝ} (hD : 0≤D) :
    |(∫ z, worstLoss S D (ActualSupport.readBoard z) ∂ActualDeletion.law μ N N)-
      (∫ z, worstLoss S D (ActualSupport.readBoard z) ∂ActualDeletion.law ν N N)| ≤ 3*N*τ := by
  let Pn := Measure.pi (fun _ : Fin N×Fin N => P)
  let A (z : Fin N×Fin N→Ω) (i j : Fin N) := X (z (i,j))
  let B (z : Fin N×Fin N→Ω) (i j : Fin N) := Y (z (i,j))
  have cell {g : Ω → ℝ} {η : Measure ℝ} [IsProbabilityMeasure η] (hg : MeasurePreserving g P η) :
      MeasurePreserving (fun (z : Fin N×Fin N→Ω) k => g (z k)) Pn (ActualDeletion.law η N N) :=
    measurePreserving_pi _ _ fun _ => hg
  have mp : MeasurePreserving (fun z i j => A z i j-B z i j) Pn
      (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => ξ) :=
    (AuxiliaryRowEnergy.curry_board (R := Fin N) (C := Fin N) ξ).comp (cell hΔ)
  have ma : Measurable A := by
    exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hX.measurable.comp (measurable_pi_apply _)
  have mb : Measurable B := by
    exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hY.measurable.comp (measurable_pi_apply _)
  have H := expected_clipped_transfer Pn A B ξ hL center τ ht var mp ma mb S hne hu hD
  have mw := BoundedDifferences.worstLoss_measurable (I := Fin N) S hD
  have rr : Measurable (@ActualSupport.readBoard (Fin N) (Fin N)) := by unfold ActualSupport.readBoard; fun_prop
  let f := fun z : ActualDeletion.Flat N N => worstLoss S D (ActualSupport.readBoard z)
  have fi (q : (Fin N×Fin N→Ω) → (Fin N → Fin N → ℝ)) (hm : Measurable q) :
      Integrable (fun z => worstLoss S D (q z)) Pn := by
    apply (integrable_const ((N:ℝ)*D)).mono' (mw.comp hm).aestronglyMeasurable
    apply ae_of_all
    intro z
    simpa only [Real.norm_eq_abs,Fintype.card_fin] using BoundedDifferences.worstLoss_bounded S hne hD (q z)
  rw [←pull_integral (cell hX) f (mw.comp rr),←pull_integral (cell hY) f (mw.comp rr)]
  change |(∫ z, worstLoss S D (A z) ∂Pn)-(∫ z, worstLoss S D (B z) ∂Pn)| ≤ _
  rw [←integral_sub (fi A ma) (fi B mb)]
  have t := norm_integral_le_integral_norm (μ := Pn) (fun z => worstLoss S D (A z)-worstLoss S D (B z))
  simp only [Real.norm_eq_abs] at t
  exact (t.trans H).trans_eq (by rw [Fintype.card_fin,←sq,Real.sqrt_sq (Nat.cast_nonneg _)]; ring)

theorem actual_board_approximation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (R N : ℕ) (S : Set (Fin N → ℝ)) (hne : S.Nonempty) (hu : ∀ x∈S, energy x≤1)
    {D : ℝ} (hd : 0≤D) :
    |(∫ z, worstLoss S D (ActualSupport.readBoard z) ∂ActualDeletion.law μ N N)-
      (∫ z, worstLoss S D (ActualSupport.readBoard z) ∂ActualDeletion.law (approxLaw μ R) N N)| ≤
      3*N*sqrt (∫ x : ℝ, x^2 ∂residualLaw μ R) := by
  let ξ := residualLaw μ R
  apply coupled_worstLoss μ id (standard μ R) μ (approxLaw μ R) ξ (MeasurePreserving.id _)
    ⟨standard_measurable μ R,rfl⟩ ⟨residual_measurable μ R,rfl⟩
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (residual_second_integrable μ h₂ R))
    (PayoffLaws.mean_zero _ (residual_symmetric μ sym R)) (sqrt_nonneg _) _ N S hne hu hd
  exact le_of_eq (sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm

open GaussianExclusion ActualDeletion ActualSupport

/-- The margin and the cap are chosen before the truncation height. The grid
resolution, grids and dimension thresholds may depend on the bounded law. -/
def uniformGain (μ : Measure ℝ) : Prop := ∀ η>0, ∃ m>0, ∃ L>0,
  ∀ᶠ R : ℕ in atTop, ∀ ρ>0, ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Fin (n+1)),
  (H.card:ℝ)≤((n+1:ℕ):ℝ)^(4/5:ℝ) → (MaskedGain.shell n η H).Nonempty →
  ∃ G : RawGrid (n+1) (MaskedGain.shell n η H) ρ L,
    m*sqrt (n+1:ℕ) ≤ ∫ z, G.score z ∂law (approxLaw μ R) (n+1) (n+1)

theorem exclusion_of_uniform_gain (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (unit : (∫ x : ℝ, x^2 ∂μ)=1) (base : uniformGain μ) : FeasibleShape.exclusion μ := by
  apply MaskedGain.exclusion_of_mask_probability μ
  intro η hη
  obtain ⟨m,hm,L,hL,grid⟩ := base η hη
  let b := m/(8*L)
  have hb : 0<b := by dsimp [b]; positivity
  have tend := (residual_tendsto μ h₂ unit).sqrt
  rw [Real.sqrt_zero] at tend
  obtain ⟨R,g,small⟩ := (grid.and (tend.eventually_lt_const (show 0<b/3 by positivity))).exists
  obtain ⟨v,hv,sg⟩ := approx_proxy μ sym R
  have second : Integrable (fun x : ℝ => x^2) (approxLaw μ R) := by
    have hi := PayoffLaws.third_of_proxy _ sg
    exact (SmoothMinimax.lower_moments (approxLaw μ R) hi).2
  obtain ⟨D,hD,ρ,hρ,mean⟩ := subset_gain_mean (approxLaw μ R) hv sg second m L hm hL
  refine ⟨b,hb,b^2/(2*D^2),by positivity,?_⟩
  filter_upwards [g ρ hρ] with n gn
  intro H card
  let N := n+1
  let S := MaskedGain.shell n η H
  have hu : ∀ x∈S, energy x=1 := fun x hx => hx.1.2.1
  by_cases sh : S.Nonempty
  · obtain ⟨G,margin⟩ := gn H card sh
    have low := mean N (Nat.succ_pos n) S sh hu G margin
    have err := actual_board_approximation μ sym h₂ R N S sh (fun x hx => (hu x hx).le) hD.le
    have room : sqrt (∫ x : ℝ, x^2 ∂residualLaw μ R) ≤ b/3 := small.le
    have coeff : m/(2*L)=4*b := by dsimp [b]; ring
    rw [coeff] at low
    have E := (abs_le.mp err).1
    have ub := mul_le_mul_of_nonneg_left room (show 0≤3*(N:ℝ) by positivity)
    have actual : (N:ℝ)*(b+b) ≤ ∫ z, worstLoss S D (readBoard z) ∂law μ N N := by
      linarith only [E,ub,low,mul_nonneg (Nat.cast_nonneg N) hb.le]
    exact (small_prob μ (Nat.succ_pos n) S b D hb hD sh actual).trans_eq (by congr 1; dsimp [N]; ring)
  · have e : {z : Flat N N | ∃ x∈S, ∀ i, rowPay (readBoard z) x i≤b}=∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun ⟨_,x,hx,_⟩ => sh ⟨x,hx⟩)
    change (law μ N N).real {z | ∃ x∈S, ∀ i, rowPay (readBoard z) x i≤b} ≤ _
    rw [e,measureReal_empty]; exact (exp_pos _).le

end GameUniqueness.FiniteVarianceApproximation
