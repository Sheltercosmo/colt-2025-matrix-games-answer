import MatrixGames.EquilibriumCertificates.CompactPlanTableComparison
import MatrixGames.EquilibriumCertificates.PaidGamePlanTopology
import MatrixGames.EquilibriumCertificates.PaidOraclePriorDuality
import MatrixGames.EquilibriumCertificates.FiniteOracleObjective

/-! Comparing the compact-policy primal to the physically evaluated empirical table value. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
open MeasureTheory FiniteExperiment FiniteExperiment.PaidOracle Behavioral ReportLottery Set
open scoped ENNReal
noncomputable section
variable {n m : ℕ} {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {η ξ : ℚ}

abbrev Assignments (n m : ℕ) (η ξ : ℚ) := Cell n m→NetMember η ξ
abbrev Alternatives (n m : ℕ) (η ξ : ℚ) := (Fin n→Fin m→ℝ) × Assignments n m η ξ

def binsAt (D : RandomizedEncoder n m (Option Y)) (ep : 0<η) (xp : 0<ξ)
    (X : Fin n→Fin m→ℝ) (d : Assignments n m η ξ) (q : Cell n m) := symbolLaw D (netOracle X ep xp d) q
instance binsAt_probability (D : RandomizedEncoder n m (Option Y)) (ep : 0<η) (xp : 0<ξ)
    (X : Fin n→Fin m→ℝ) (d : Assignments n m η ξ) (q : Cell n m) : IsProbabilityMeasure (binsAt D ep xp X d q) := by
  unfold binsAt; infer_instance

def channelsAt (D : RandomizedEncoder n m (Option Y)) (ep : 0<η) (xp : 0<ξ)
    (X : Fin n→Fin m→ℝ) (d : Assignments n m η ξ) := (binEnvironment (binsAt D ep xp X d) X 0).obs

def compactValue (D : RandomizedEncoder n m (Option Y)) (ep : 0<η) (xp : 0<ξ) (A : Fin n→Fin m→ℝ)
    (ε α : ℝ) (U H : ℕ) := optimal (channelsAt D ep xp A)
      (fun j : Alternatives n m η ξ => channelsAt D ep xp j.1 j.2)
      (fun j (x : SimplexReport n m) => Good j.1 ε x.1.val x.2.val) U H α

private theorem cost_ignores_good (ν : Cell n m→Measure (Option Y)) [∀ q,IsProbabilityMeasure (ν q)]
    (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) (H : ℕ) (h : History n m Y) (S : Set (BoardPlans n m Y))
    (μ : Measure (BoardPlans n m Y)) :
    chargeLaw (binEnvironment ν A ε) U false H h S μ =
      chargeLaw (O:=SimplexReport n m) ⟨(binEnvironment ν A 0).obs,Set.univ⟩ U false H h S μ := by
  induction H generalizing h S with
  | zero => rfl
  | succ H ih =>
    simp only [chargeLaw,stopMass,ih]; rfl

theorem compact_le_physical [NeZero n] [NeZero m] (D : RandomizedEncoder n m (Option Y)) (ep : 0<η) (xp : 0<ξ)
    (A : Fin n→Fin m→ℝ) (ε α : ℝ) (U H N : ℕ) (np : 0<N) :
    compactValue D ep xp A ε α U H≤physicalValue D ep xp A ε α U H N := by
  apply le_iInf; intro T
  by_cases inf : physicalPrice T.val D ep xp A ε U=⊤
  · exact le_top.trans_eq inf.symm
  let r := (physicalPrice T.val D ep xp A ε U).toReal
  have eq : ENNReal.ofReal r=physicalPrice T.val D ep xp A ε U := ENNReal.ofReal_toReal inf
  letI : BorelSpace (BoardPlans n m Y) := paid_game_borel
  letI : OpensMeasurableSpace (BoardPlans n m Y) := BorelSpace.opensMeasurable
  obtain ⟨μ,hm⟩ := public_to_compact np T.val
  apply (sInf_le (a:=ENNReal.ofReal r) ?_).trans eq.le
  refine ⟨r,ENNReal.toReal_nonneg,⟨μ,?_,?_⟩,rfl⟩
  · intro d
    change chargeLaw (O:=SimplexReport n m) ⟨(binEnvironment (binsAt D ep xp A d) A 0).obs,Set.univ⟩ U false H [] Set.univ μ≤_
    rw [←cost_ignores_good (binsAt D ep xp A d) A ε,eq]
    exact ((hm A (binsAt D ep xp A d) ε U).1).trans (le_iSup
      (fun j : Assignments n m η ξ => ENNReal.ofReal (observableCost T.val (channel D (netOracle A ep xp j)) ε U)) d)
  · rintro ⟨B,d⟩
    exact ((hm B (binsAt D ep xp B d) ε U).2).trans (ENNReal.ofReal_le_ofReal (T.property B d))

theorem rounded_le_compact (D : RandomizedEncoder n m (Option Y)) (ep : 0<η) (xp : 0<ξ)
    (A : Fin n→Fin m→ℝ) {ε α γ : ℝ} (prec : 0<ε) (ap : 0≤α) (gp : 0<γ) (U H N : ℕ) (en : enough n m N γ) :
    physicalValue D ep xp A ε (α+γ) U H N ≤ compactValue D ep xp A ε α U H := by
  apply le_sInf
  rintro _ ⟨r,rp,⟨μ,cost,valid⟩,rfl⟩
  letI : BorelSpace (BoardPlans n m Y) := paid_game_borel
  letI : OpensMeasurableSpace (BoardPlans n m Y) := BorelSpace.opensMeasurable
  obtain ⟨T,ht⟩ := compact_to_public μ H prec gp en
  have eligible : physicalGood T D ep xp ε (α+γ) := by
    intro B d
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg ap gp.le)).mp
    rw [ENNReal.ofReal_add ap gp.le]
    exact ((ht B (binsAt D ep xp B d) U).2).trans (add_le_add_right (valid (B,d)) _)
  refine (iInf_le (fun t : {T : Public (Cell n m) Y n m N H // physicalGood T D ep xp ε (α+γ)} =>
    physicalPrice t.1 D ep xp A ε U) ⟨T,eligible⟩).trans ?_
  apply iSup_le; intro d
  have goal := (ht A (binsAt D ep xp A d) U).1
  exact (goal.trans (cost_ignores_good (binsAt D ep xp A d) A ε U H [] Set.univ μ)).le.trans (cost d)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
