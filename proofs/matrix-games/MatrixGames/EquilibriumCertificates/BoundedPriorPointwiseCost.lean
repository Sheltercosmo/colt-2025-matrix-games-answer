import MatrixGames.EquilibriumCertificates.EqualPriceDuality
import MatrixGames.EquilibriumCertificates.CompactOracleValue
import MatrixGames.EquilibriumCertificates.ComputablePriorSize
import MatrixGames.EquilibriumCertificates.RoundedConfidenceComparison

/-! A bounded list of equal-price alternatives approximates the original pointwise cost. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
open MeasureTheory FiniteExperiment EnvironmentPrior OrderedRing ReportLottery BlockContrast OracleBudget
open scoped BigOperators ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {η ξ ε δ e : ℚ}

def listValue (D : RandomizedEncoder n m (Option Y)) (yp : 0<η) (xp : 0<ξ) (A : Board n m)
    (ε α : ℝ) (U H k : ℕ) := equalValue (channelsAt D yp xp A)
      (fun j : Alternatives n m η ξ => channelsAt D yp xp j.1 j.2)
      (fun j (x : SimplexReport n m) => Good j.1 ε x.1.val x.2.val) U H k α

theorem list_comparison (D : RandomizedEncoder n m (Option Y)) (yp : 0<η) (xp : 0<ξ) (A : Board n m)
    (ε α : ℝ) (ap : 0<α) (U H k : ℕ) (kp : 0<k) {a : ℝ} (prec : 0<a) (size : 4≤k*a^2)
    (tail : 2*(signedCount (Fintype.card (Address (Cell n m) Y H)) n m k:ℝ)*Real.exp (-(k:ℝ)*a^2/32)≤1) :
    let V := compactValue D yp xp A ε α U H
    let F := listValue D yp xp A ε α U H k
    F≤V ∧ V≤F+ENNReal.ofReal (Fintype.card (Address (Cell n m) Y H)*((U:ℝ)/α*a)) := by
  let t := channelsAt D yp xp A
  let p := fun j : Alternatives n m η ξ => channelsAt D yp xp j.1 j.2
  let g := fun (j : Alternatives n m η ξ) (x : SimplexReport n m) => Good j.1 ε x.1.val x.2.val
  have gc (j : Alternatives n m η ξ) : IsClosed {x | g j x} := compact_report_good j.1 ε
  letI : SecondCountableTopology Unit := Finite.toSecondCountableTopology
  letI : SecondCountableTopology (SimplexReport n m) := by unfold SimplexReport; infer_instance
  letI : SecondCountableTopology (Unit⊕SimplexReport n m) := inferInstance
  letI : SecondCountableTopology ((Unit⊕SimplexReport n m)⊕Cell n m) := inferInstance
  letI : SecondCountableTopology (PaidOracle.Plan (Cell n m) Y (SimplexReport n m)) := inferInstance
  letI : CompactSpace (PaidOracle.Plan (Cell n m) Y (SimplexReport n m)) := inferInstance
  letI : T2Space (PaidOracle.Plan (Cell n m) Y (SimplexReport n m)) := inferInstance
  letI : WeaklyLocallyCompactSpace (PaidOracle.Plan (Cell n m) Y (SimplexReport n m)) := inferInstance
  letI : R1Space (PaidOracle.Plan (Cell n m) Y (SimplexReport n m)) := inferInstance
  letI : RegularSpace (PaidOracle.Plan (Cell n m) Y (SimplexReport n m)) :=
    .of_hasBasis isCompact_isClosed_basis_nhds fun _ _ ⟨_,_,closed⟩ => closed
  letI : TopologicalSpace.PseudoMetrizableSpace (PaidOracle.Plan (Cell n m) Y (SimplexReport n m)) :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology _
  letI : BorelSpace (PaidOracle.Plan (Cell n m) Y (SimplexReport n m)) := paid_game_borel
  exact ⟨list_le_optimal t p g gc (Nat.cast_nonneg U) ap H kp,
    optimal_le_list t p (fun j => j.1) asAnswer ε gc (Nat.cast_nonneg U) ap H prec size tail⟩

end

/-- The approximation precision charged to a single history. -/
def priorTolerance (J U : ℕ) (α e : ℚ) : ℚ := e/((J+1)*(1+U/α))

theorem prior_tolerance_spec (J U : ℕ) {α e : ℚ} (ap : 0<α) (ep : 0<e) :
    0<priorTolerance J U α e ∧ (J:ℚ)*(U/α*priorTolerance J U α e)≤e := by
  let a := priorTolerance J U α e
  have pos : 0<a := by dsimp [a,priorTolerance]; positivity
  have id : ((J:ℚ)+1)*(1+U/α)*a=e := by
    dsimp [a,priorTolerance]
    exact mul_div_cancel₀ e (by positivity : ((J:ℚ)+1)*(1+U/α) ≠ 0)
  refine ⟨pos,?_⟩
  change (J:ℚ)*(U/α*a)≤e
  nlinarith only [id,mul_nonneg (Nat.cast_nonneg J) pos.le,
    mul_nonneg (div_nonneg (Nat.cast_nonneg U) ap.le) pos.le,pos.le]

noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {η ε δ e : ℚ}

/-- Compute the geometry, finite window and number of alternatives. Each list
entry is an arbitrary real board with one genuine retained noise law per cell. -/
def plannedList (A : Board n m) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :=
  let g := compute n m η ε δ e
  let b := compute_certified n m yp ep dp acc
  let W := window g.windowBins
  let U := sweepLength n m g.backup
  let J := Fintype.card (Address (Cell n m) (↥W) g.horizon)
  let α := δ+3*g.γ
  let a := priorTolerance J U α e
  let D := gridEncoder W (fun q => A q.1 q.2) (g.h:ℝ) (g.r:ℝ) (Rat.cast_pos.mpr b.rpos)
  listValue D yp b.ξpos A ε α U g.horizon (priorSize J n m a)

theorem original_list_bounds (A : Board n m) (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :
    let T := pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
    let F := plannedList A yp ep dp acc
    F≤T+ENNReal.ofReal (3*(e:ℝ)) ∧ T≤F+ENNReal.ofReal (4*(e:ℝ)) := by
  let g := compute n m η ε δ e
  have b := compute_certified n m yp ep dp acc
  let W := window g.windowBins
  let U := sweepLength n m g.backup
  let J := Fintype.card (Address (Cell n m) (↥W) g.horizon)
  let α := δ+3*g.γ
  let a := priorTolerance J U α e
  let k := priorSize J n m a
  let D := gridEncoder W (fun q => A q.1 q.2) (g.h:ℝ) (g.r:ℝ) (Rat.cast_pos.mpr b.rpos)
  have gp : 0<g.γ := b.γpos
  have ap : 0<α := by dsimp [α]; positivity
  obtain ⟨prec,loss⟩ := prior_tolerance_spec J U ap acc
  obtain ⟨kp,size,tail⟩ := prior_size_certified J n m prec
  have dual := list_comparison D yp b.ξpos A ε α (Rat.cast_pos.mpr ap) U g.horizon k kp (Rat.cast_pos.mpr prec) size tail
  have smaller := compact_le_physical D yp b.ξpos A ε α U g.horizon g.reports b.reports_pos
  have actual := (finite_oracle_sandwich A yp ep dp acc).1
  have larger := rounded_le_compact D yp b.ξpos A (ε:=(ε:ℝ)) (α:=(α:ℝ)) (Rat.cast_pos.mpr ep)
    (Rat.cast_nonneg.mpr ap.le) (Rat.cast_pos.mpr gp) U g.horizon g.reports b.enough_reports
  have reverse := rounded_confidence_comparison A yp ep dp acc
  have eq : (α:ℝ)=(δ:ℝ)+3*(g.γ:ℝ) := by dsimp [α]; norm_cast
  have eq' : (α:ℝ)+(g.γ:ℝ)=(δ:ℝ)+4*(g.γ:ℝ) := by rw [eq]; ring
  have low : physicalValue D yp b.ξpos A ε α U g.horizon g.reports ≤
      pointwise A (sqNN (η:ℝ)) ε δ + ENNReal.ofReal (3*(e:ℝ)) := by rw [eq]; exact actual
  rw [eq'] at larger
  have e' : (J:ℝ)*((U:ℝ)/(α:ℝ)*(a:ℝ))≤(e:ℝ) := by exact_mod_cast loss
  have far := dual.2.trans (add_le_add_left (ENNReal.ofReal_le_ofReal e') _)
  refine ⟨dual.1.trans (smaller.trans low),reverse.trans ((add_le_add_right (larger.trans far) _).trans_eq ?_)⟩
  rw [add_assoc,←ENNReal.ofReal_add (Rat.cast_nonneg.mpr acc.le) (by positivity)]
  congr 2; ring

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
