import MatrixGames.RowDeletedFeasibleDiameter
import MatrixGames.FiniteVarianceDirectionExclusion
import MatrixGames.FiniteVarianceValueTails

/-! Shape of probability weights in the natural simplex units N w_j,
simultaneously for every exact optimal strategy. -/
namespace GameUniqueness.SimplexShape
open Real Filter Set MeasureTheory ProbabilityTheory ActualDeletion ActualSupport
  ValueFromShape Residual
open scoped Topology BigOperators

def close {N : ℕ} (w : Fin N → ℝ) (ε : ℝ) : Prop :=
  ∃ P : ProbabilityMeasure (Fin N × ℝ),
    (∀ j : Fin N, ((P : Measure (Fin N × ℝ)).map Prod.fst).real {j} = (N:ℝ)⁻¹) ∧
    (P : Measure (Fin N × ℝ)).map Prod.snd=gaussianReal 0 1 ∧
    (∫ t : Fin N × ℝ, |(N:ℝ)*w t.1-sqrt (2*π)*max t.2 0| ∂(P : Measure (Fin N × ℝ))) ≤ ε

theorem from_unit {N : ℕ} (hn : 0<N) {w : Fin N → ℝ} (nn : ∀ j,0≤w j) {η : ℝ}
    (wclose : Close w η) : close w (2*sqrt π*η) := by
  obtain ⟨u,P,unit,mass,rfl,idx,gauss,cost⟩ := wclose
  let μ : Measure (Fin N × ℝ) := P
  let X := fun j => sqrt N*u j
  let m := (∑ j, X j)/N
  let Z := fun t : ℝ => sqrt 2*max t 0
  have hN : 0<(N:ℝ) := by exact_mod_cast hn
  have hm : 0<m := by dsimp [m,X]; rw [←Finset.mul_sum]; positivity
  have hmX : m=(sqrt N*(∑ j,u j))/N := by dsimp [m,X]; rw [Finset.mul_sum]
  have wm (j) : (N:ℝ)*(u j/(∑ i, u i))=X j/m := by
    rw [hmX]; dsimp [X]; field_simp [mass.ne',(sqrt_pos.mpr hN).ne']; ring
  have non (j) : 0≤X j := by
    have h := mul_nonneg (nn j) mass.le
    rw [div_mul_cancel₀ _ mass.ne'] at h
    exact mul_nonneg (sqrt_nonneg _) h
  have um : Measurable X := Measurable.of_discrete
  have gz : Measurable Z := by dsimp [Z]; fun_prop
  have gx : Integrable Z (gaussianReal 0 1) := Integrable.of_integral_ne_zero (by
    dsimp [Z]; rw [Shape.gaussian_direction_mean]; positivity)
  have px : MeasurePreserving Prod.fst μ (μ.map Prod.fst) := ⟨measurable_fst,rfl⟩
  have pz : MeasurePreserving Prod.snd μ (gaussianReal 0 1) := ⟨measurable_snd,gauss⟩
  have xi : Integrable (fun t : Fin N × ℝ => X t.1) μ := (px.integrable_comp um.aestronglyMeasurable).2 Integrable.of_finite
  have zi : Integrable (fun t : Fin N × ℝ => Z t.2) μ := (pz.integrable_comp gz.aestronglyMeasurable).2 gx
  have xm : (∫ t, X t.1 ∂μ)=m := by
    rw [←integral_map (f:=X) measurable_fst.aemeasurable um.aestronglyMeasurable,integral_fintype _ Integrable.of_finite]
    simp only [μ,idx,smul_eq_mul,← Finset.mul_sum,m,div_eq_inv_mul]
  have point (t : Fin N × ℝ) :
      |X t.1/m-sqrt π*Z t.2| ≤ |m⁻¹-sqrt π| * X t.1+sqrt π*|X t.1-Z t.2| := by
    rw [show X t.1/m-sqrt π*Z t.2=(m⁻¹-sqrt π)*X t.1+sqrt π*(X t.1-Z t.2) by ring]
    simpa only [abs_mul,abs_of_nonneg (non _),abs_of_nonneg (sqrt_nonneg _)] using abs_add_le ((m⁻¹-sqrt π)*X t.1) (sqrt π*(X t.1-Z t.2))
  have i₁ : Integrable (fun t : Fin N × ℝ => |m⁻¹-sqrt π| * X t.1) μ := xi.const_mul _
  have i₂ : Integrable (fun t : Fin N × ℝ => sqrt π * |X t.1-Z t.2|) μ := (xi.sub zi).abs.const_mul _
  have i₀ := ((xi.div_const m).sub (zi.const_mul (sqrt π))).abs
  have b := integral_mono i₀ (i₁.add i₂) point
  change _ ≤ ∫ t, |m⁻¹-sqrt π| * X t.1+sqrt π*|X t.1-Z t.2| ∂μ at b
  rw [integral_add i₁ i₂,integral_const_mul (μ:=μ) |m⁻¹-sqrt π| (fun t : Fin N × ℝ => X t.1),xm,
    integral_const_mul (μ:=μ) (sqrt π) (fun t : Fin N × ℝ => |X t.1-Z t.2|)] at b
  have XX : |m⁻¹-sqrt π| * m = sqrt π*|m-1/sqrt π| := by
    calc
      _ = |(m⁻¹-sqrt π)*m| := by rw [abs_mul,abs_of_nonneg hm.le]
      _ = |-(sqrt π*(m-1/sqrt π))| := by congr 1; field_simp
      _ = _ := by rw [abs_neg,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  refine ⟨P,idx,gauss,?_⟩
  have shape := (StrategyThreshold.mean_error X μ idx gauss).trans cost
  rw [XX] at b
  have bd := add_le_add (mul_le_mul_of_nonneg_left shape (sqrt_nonneg π))
    (mul_le_mul_of_nonneg_left cost (sqrt_nonneg π))
  simp_rw [wm,show sqrt (2*π)=sqrt π*sqrt 2 by rw [sqrt_mul (by norm_num : (0:ℝ)≤2),mul_comm],mul_assoc]
  exact b.trans (bd.trans_eq (by ring))

theorem all (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) (ε : ℝ) (he : 0<ε) :
    ∃ C>0, ∃ c>0, ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real
      {z | ∃ w, (RowOptimalAt (readBoard z) (Selector.v (readBoard z)) w ∨
        ColOptimalAt (readBoard z) (Selector.v (readBoard z)) w) ∧
        ¬(close w ε ∧ |(n+1:ℕ)*energy w-π|<ε)} ≤ C*exp (-c*(n+1)) := by
  obtain ⟨θ,hθ,en⟩ := DeletedFeasibleGeometry.energy_of_close ε he
  let η := min θ (ε/(2*sqrt π))
  have hη : 0<η := lt_min hθ (by positivity)
  obtain ⟨C,hC,c,hc,H⟩ := GeneralValueTails.all_optimizers_shape μ sym h₂ (var ▸ sq_pos_of_pos hσ)
    (FiniteVarianceGeometry.exclusion μ sym h₂ σ hσ var) η hη
  refine ⟨C,hC,c,hc,?_⟩
  filter_upwards [H] with n h
  apply (measureReal_mono (μ:=law μ (n+1) (n+1)) ?_).trans h
  rintro z ⟨w,hw,bad⟩ both
  obtain ⟨nn,cl⟩ : IsStrategy w ∧ Close w η := hw.elim (fun h => ⟨h.1,both.1 w h⟩) (fun h => ⟨h.1,both.2 w h⟩)
  apply bad
  refine ⟨?_,en _ (Nat.succ_pos n) w (cl.mono (min_le_left ..))⟩
  have good := from_unit (Nat.succ_pos n) nn.1 (cl.mono (min_le_right ..))
  convert good using 2
  field_simp

end GameUniqueness.SimplexShape
