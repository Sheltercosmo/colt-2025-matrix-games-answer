import MatrixGames.FiniteVarianceValueTails

/-! On a shape-typical board every exact optimizer assigns o(1/sqrt N)
to each coordinate, uniformly at each fixed positive tolerance. -/
namespace GameUniqueness.OptimalCoordinateBound
open MeasureTheory ProbabilityTheory Real Filter Set ValueFromShape ActualSupport ActualDeletion
open scoped Topology

theorem of_close (ε : ℝ) (he : 0<ε) :
    ∃ η>0, ∃ M : ℕ, ∀ N≥M, ∀ w : Fin N → ℝ, Close w η → ∀ i, sqrt N*w i<ε := by
  classical
  by_contra! H
  have bad (n : ℕ) := H (1/((n:ℝ)+1)) (by positivity) (n+1)
  choose N hN w hw j fail using bad
  unfold Close at hw
  choose u P unit mass eqn idx gauss cheap using hw
  have grow := tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hN n)) tendsto_id
  have cz := squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) cheap
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨d,hd,small⟩ := DirectionCoupling.infinitesimal_from_couplings N grow
    (fun n => (Nat.succ_pos n).trans_le (hN n)) u unit (fun n => (P n : Measure _)) idx gauss cz
  let m := 1/sqrt π
  have hm : 0<m := by dsimp [m]; positivity
  let s := fun n => (∑ i, sqrt (N n)*u n i)/(N n)
  have ml : Tendsto s atTop (𝓝 m) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => StrategyThreshold.mean_error _ _ (idx n) (gauss n)) cz
  obtain ⟨n,hs,ht⟩ := ((ml.eventually_const_lt (half_lt_self hm)).and
    (hd.eventually_lt_const (show 0<ε*(m/2) by positivity))).exists
  have sq := sq_sqrt (Nat.cast_nonneg (α:=ℝ) (N n))
  have Npos : 0<(N n:ℝ) := Nat.cast_pos.mpr ((Nat.succ_pos n).trans_le (hN n))
  have rt := sqrt_pos.mpr Npos
  have eq : s n * sqrt (N n)=∑ i, u n i := by
    dsimp [s]
    rw [←Finset.mul_sum]
    field_simp
    nlinarith only [congrArg (fun t : ℝ => t*(∑ i,u n i)) sq]
  have far := fail n
  rw [eqn n,←mul_div_assoc,le_div_iff₀ (mass n),←eq] at far
  have tiny := (le_abs_self (u n (j n))).trans (small n _)
  have bound : ε*s n ≤ u n (j n) := le_of_mul_le_mul_right (by nlinarith only [far] : ε*s n*sqrt (N n) ≤ u n (j n)*sqrt (N n)) rt
  linarith only [ht,tiny,bound,mul_lt_mul_of_pos_left hs he]

theorem all_rows (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) (geom : FeasibleShape.exclusion μ) (ε : ℝ) (he : 0<ε) :
    ∃ C>0, ∃ c>0, ∀ᶠ n : ℕ in atTop, let N := n+1
      (law μ N N).real {z | ∃ p, RowOptimalAt (readBoard z) (Selector.v (readBoard z)) p ∧
        ∃ i, ε ≤ sqrt N*p i} ≤ C*exp (-c*N) := by
  obtain ⟨η,hη,M,tiny⟩ := of_close ε he
  obtain ⟨C,hC,c,hc,rare⟩ := GeneralValueTails.all_optimizers_shape μ sym h₂ hv geom η hη
  refine ⟨C,hC,c,hc,?_⟩
  filter_upwards [rare,eventually_ge_atTop M] with n bd hM
  dsimp only at ⊢
  rw [Nat.cast_add_one]
  apply (measureReal_mono _).trans bd
  rintro z ⟨p,hp,i,fail⟩ good
  exact (not_le.mpr (tiny _ (hM.trans (Nat.le_succ n)) p (good.1 p hp) i)) (by simpa using fail)

end GameUniqueness.OptimalCoordinateBound
