import MatrixGames.EquilibriumCertificates.FiniteOracleObjective

/-! A zero-direct-error finite policy supplying the initial optimization bracket. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open Behavioral FiniteExperiment MeasureTheory
open scoped ENNReal
variable {n m N : ℕ} {Y : Type*}

/-- At every possible depth the initial node defers with probability one. -/
noncomputable def fallbackNode (Q : Type*) [Fintype Q] [DecidableEq Q] (n m N : ℕ) : PublicNode Q n m N :=
  ⟨pureLottery (.inl false),fun _ => (0,0)⟩
noncomputable def fallbackTree (n m N : ℕ) (Y : Type*) : (H : ℕ) → Public (Cell n m) Y n m N H
  | 0 => .leaf (fallbackNode _ _ _ _)
  | k+1 => .step (fallbackNode _ _ _ _) (fun _ _ => fallbackTree n m N Y k)

private theorem fallback_probability (H : ℕ) (b : Bins (Cell n m) Y) (p : Probe n m) (ε : ℝ) (t : ℕ) :
    probability b p ε (fallbackTree n m N Y H) t = deferScore p ε t := by
  classical
  cases H <;> simp [fallbackTree,probability,mix,fallbackNode,pureLottery,ite_mul]

variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
theorem fallback_table (H : ℕ) (ν : Slots n m H→Measure (Option Y)) [∀ t,IsProbabilityMeasure (ν t)]
    (A : Fin n→Fin m→ℝ) (ε U : ℝ) :
    observableRisk (fallbackTree n m N Y H) ν (.failure A) ε=0 ∧
      observableCost (fallbackTree n m N Y H) ν ε U=U := by
  classical
  have wt (k : Fin (H+1)) : (k.val:ℝ) * deferScore (n:=n) (m:=m) (.metadata (fun t _ => decide (t=k.val))) ε 0=0 := by
    by_cases hz : k.val=0 <;> simp [deferScore,test,hz,eq_comm]
  constructor
  · simp [observableRisk,fallback_probability,deferScore,test]
  · simp only [observableCost,charge,fallback_probability,wt,Finset.sum_const_zero,zero_add]
    simp [deferScore,test,←Finset.sum_mul,binLottery]

theorem fallback_bound {η ξ : ℚ} (D : RandomizedEncoder n m (Option Y)) (ep : 0<η) (xp : 0<ξ)
    (A : Fin n→Fin m→ℝ) (ε α : ℝ) (ha : 0≤α) (U H N : ℕ) :
    physicalValue D ep xp A ε α U H N≤(U:ℝ≥0∞) := by
  let T := fallbackTree n m N Y H
  have g : physicalGood T D ep xp ε α := fun B d =>
    ((fallback_table H (channel D (netOracle B ep xp d)) B ε U).1).le.trans ha
  apply (iInf_le (fun S : {T : Public (Cell n m) Y n m N H // physicalGood T D ep xp ε α} =>
    physicalPrice S.1 D ep xp A ε U) ⟨T,g⟩).trans
  apply iSup_le; intro d
  change ENNReal.ofReal (observableCost (fallbackTree n m N Y H) _ _ _)≤_
  rw [(fallback_table H (channel D (netOracle A ep xp d)) A ε U).2, ENNReal.ofReal_natCast]

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
