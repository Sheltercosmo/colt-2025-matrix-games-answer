import MatrixGames.EquilibriumCertificates.BoundedPriorPointwiseCost
import MatrixGames.EquilibriumCertificates.RealBellmanSupremum
import MatrixGames.EquilibriumCertificates.ObservationLowerBounds

/-! A real, finite-prior Bellman supremum approximates the original sample complexity. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
open MeasureTheory FiniteExperiment EnvironmentPrior OrderedRing ReportLottery BlockContrast OracleBudget Filter
open scoped BigOperators ENNReal Topology
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {η ε δ e ρ : ℚ}

theorem real_planned_formula (A : Board n m) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :
    let g := compute n m η ε δ e
    let b := compute_certified n m yp ep dp acc
    let W := window g.windowBins
    let U := sweepLength n m g.backup
    let J := Fintype.card (Address (Cell n m) (↥W) g.horizon)
    let α := δ+3*g.γ
    let k := priorSize J n m (priorTolerance J U α e)
    let D := gridEncoder W (fun q => A q.1 q.2) (g.h:ℝ) (g.r:ℝ) (Rat.cast_pos.mpr b.rpos)
    let t := channelsAt D yp b.ξpos A
    let p := fun j : Alternatives n m η g.ξ => channelsAt D yp b.ξpos j.1 j.2
    let good := fun (j : Alternatives n m η g.ξ) (x : SimplexReport n m) => Good j.1 ε x.1.val x.2.val
    (plannedList A yp ep dp acc).toReal =
      ⨆ s : EqualPrice (Assignments n m η g.ξ) (Alternatives n m η g.ξ) k (U:ℝ) (α:ℝ),
        listPrice t p good (U:ℝ) g.horizon (α:ℝ) s := by
  let g := compute n m η ε δ e
  have b := compute_certified n m yp ep dp acc
  obtain ⟨d,_⟩ := binned_net_assignment yp b.ξpos (noiseless A (sqNN (η:ℝ)))
  letI : Nonempty (Assignments n m η g.ξ) := ⟨d⟩
  letI : Nonempty (Alternatives n m η g.ξ) := ⟨A,d⟩
  have gp : 0<g.γ := b.γpos
  exact real_equal_value _ _ _ (Nat.cast_nonneg _) (Rat.cast_pos.mpr (show 0<δ+3*g.γ by positivity)) _ _

theorem planned_list_finite (A : Board n m) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :
    plannedList A yp ep dp acc ≠ ⊤ := by
  let g := compute n m η ε δ e
  have gp : 0<g.γ := (compute_certified n m yp ep dp acc).γpos
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  unfold plannedList listValue
  apply equal_value_le_budget
  exact Rat.cast_nonneg.mpr (by positivity : 0≤δ+3*g.γ)

theorem real_list_bounds (A : Board n m) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :
    let T := pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
    let F := (plannedList A yp ep dp acc).toReal
    T≠⊤ ∧ F-3*(e:ℝ)≤T.toReal ∧ T.toReal≤F+4*(e:ℝ) := by
  let T := pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
  let V := plannedList A yp ep dp acc
  have vf : V≠⊤ := planned_list_finite A yp ep dp acc
  obtain ⟨hl,hr⟩ := original_list_bounds A yp ep dp acc
  have tf : T≠⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨vf,ENNReal.ofReal_ne_top⟩) hr
  have el : 0≤3*(e:ℝ) := by positivity
  have er : 0≤4*(e:ℝ) := by positivity
  have l := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨tf,ENNReal.ofReal_ne_top⟩) hl
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨vf,ENNReal.ofReal_ne_top⟩) hr
  rw [ENNReal.toReal_add tf ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal el] at l
  rw [ENNReal.toReal_add vf ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal er] at r
  exact ⟨tf,sub_le_iff_le_add.mpr l,r⟩

def resolution (ρ : ℚ) := min 1 ρ / 16

theorem resolution_pos (hp : 0<ρ) : 0<resolution ρ := div_pos (lt_min zero_lt_one hp) (by norm_num)

/-- Requested rational accuracy for the ordinary real Bellman supremum. -/
theorem bounded_prior_approximation (A : Board n m) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (hp : 0<ρ) :
    |(pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)).toReal -
      (plannedList A yp ep dp (resolution_pos hp)).toReal| ≤ (ρ:ℝ) := by
  obtain ⟨_,l,r⟩ := real_list_bounds A yp ep dp (resolution_pos hp)
  have tiny : 4*(resolution ρ : ℝ)≤(ρ:ℝ) := by
    have m : min 1 ρ≤ρ := min_le_right .. 
    have t : 4*resolution ρ≤ρ := by unfold resolution; linarith
    exact_mod_cast t
  have positive : 0<(resolution ρ:ℝ) := Rat.cast_pos.mpr (resolution_pos hp)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The same formula converges along every net of positive rational accuracies tending to zero. -/
theorem bounded_prior_tendsto {ι : Type*} {l : Filter ι} (A : Board n m)
    (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (ρ : ι→ℚ) (hp : ∀ i,0<ρ i)
    (h : Tendsto (fun i => (ρ i:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => (plannedList A yp ep dp (resolution_pos (hp i))).toReal) l
      (𝓝 (pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)).toReal) := by
  apply Metric.tendsto_nhds.mpr
  intro a ap
  filter_upwards [h.eventually (gt_mem_nhds ap)] with i hi
  rw [Real.dist_eq,abs_sub_comm]
  exact (bounded_prior_approximation A yp ep dp (hp i)).trans_lt hi

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
