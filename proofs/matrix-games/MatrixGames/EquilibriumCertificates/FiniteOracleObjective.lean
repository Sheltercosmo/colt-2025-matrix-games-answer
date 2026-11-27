import MatrixGames.EquilibriumCertificates.FiniteTableOracle
import MatrixGames.EquilibriumCertificates.FiniteNoiseOracle
import MatrixGames.EquilibriumCertificates.BoundedPrefixDecision

/-! # The finite objective evaluated on physical observation channels

The target price is maximized over fixed independent noise laws at the
specified board. The direct-return probability is constrained simultaneously
at every real board. Each noise law in the finite menu is admissible.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Function Behavioral BlockContrast
open scoped NNReal ENNReal
noncomputable section
variable {n m H N : ℕ} {η ξ : ℚ} {Y : Type*} [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]

abbrev channel (D : RandomizedEncoder n m (Option Y)) {A : Fin n→Fin m→ℝ} {c : ℝ≥0}
    (E : CellLaws A c) (t : Slots n m H) := symbolLaw D E t.2

def physicalGood (T : Public (Cell n m) Y n m N H) (D : RandomizedEncoder n m (Option Y))
    (ep : 0<η) (xp : 0<ξ) (ε α : ℝ) := ∀ (B : Fin n→Fin m→ℝ) (d : Cell n m→NetMember η ξ),
  observableRisk T (channel D (netOracle B ep xp d)) (.failure B) ε ≤ α

def physicalPrice (T : Public (Cell n m) Y n m N H) (D : RandomizedEncoder n m (Option Y))
    (ep : 0<η) (xp : 0<ξ) (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) :=
  ⨆ d : Cell n m→NetMember η ξ,ENNReal.ofReal (observableCost T (channel D (netOracle A ep xp d)) ε U)

def physicalValue (D : RandomizedEncoder n m (Option Y)) (ep : 0<η) (xp : 0<ξ) (A : Fin n→Fin m→ℝ)
    (ε α : ℝ) (U H N : ℕ) := ⨅ T : {T : Public (Cell n m) Y n m N H // physicalGood T D ep xp ε α},
    physicalPrice T.1 D ep xp A ε U

private theorem chargedTime_m (U : ℕ) : Measurable (fun v : ℕ×Option (Answer n m) => (chargedTime U v:ℝ≥0∞)) := by
  have m := charged_measurable (n:=n) (m:=m) (U:ℝ)
  convert m.ennreal_ofReal using 1
  funext v; simp [charged_cast]

theorem observable_transfer (T : Public (Cell n m) Y n m N H) (np : 0<N) (hp : 0<H)
    (P Q : Cell n m→Measure (Option Y)) [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    {s : ℝ≥0∞} (fit : ∀ i,TestBound (P i) (Q i) s) (A : Fin n→Fin m→ℝ) (ε : ℝ) (U : ℕ) :
    let d := (H*n*m:ℕ)*s
    ENNReal.ofReal (observableRisk T (fun j => P j.2) (.failure A) ε) ≤ ENNReal.ofReal (observableRisk T (fun j => Q j.2) (.failure A) ε)+d ∧
    ENNReal.ofReal (observableCost T (fun j => P j.2) ε U) ≤ ENNReal.ofReal (observableCost T (fun j => Q j.2) ε U)+(H+U:ℕ)*d := by
  let k := Fintype.card (Slots n m H)
  have dist := tensor_test (Slots n m H) (fun j => P j.2) (fun j => Q j.2) (fun j => fit j.2)
  have transfer := product_test dist (show TestBound (seedsLaw H) (seedsLaw H) 0 from fun _ _ _ => by simp)
  have size : Fintype.card (Slots n m H)=H*n*m := by simp [Slots,Cell,Nat.mul_assoc]
  rw [size,add_zero] at transfer
  constructor
  · rw [execute_risk_ennreal np,execute_risk_ennreal np]
    exact test_event transfer ((lastRecord_m _ H) (directBad_m A ε))
  · rw [execute_cost_ennreal np,execute_cost_ennreal np]
    apply test_charge transfer (H+U) (by omega) ((chargedTime_m U).comp (lastRecord_m _ H))
    intro w
    let out := lastRecord (execute np T) H w.2 w.1
    have clock : out.1 ≤ H := (terminal_time (execute np T) H _ _ H (u:=out.1) (x:=out.2)
      (bounded_terminal (execute np T) H w.2 w.1)).1
    change (chargedTime U out:ℝ≥0∞) ≤ ((H+U:ℕ):ℝ≥0∞)
    exact_mod_cast (show chargedTime U out≤H+U by unfold chargedTime; split <;> omega)

theorem net_transfer {W : Finset ℤ} (T : Public (Cell n m) (↥W) n m N H) (np : 0<N) (hp : 0<H)
    (ep : 0<η) (xp : 0<ξ) {A : Fin n→Fin m→ℝ} (E : CellLaws A (sqNN (η:ℝ)))
    (o : Cell n m→ℝ) (h r : ℝ) (rp : 0<r) (ε : ℝ) (U : ℕ) :
    let D := gridEncoder W o h r rp
    let z := (H*n*m:ℕ)*ENNReal.ofReal ((ξ:ℝ)/(2*r))
    ∃ f : Cell n m→NetMember η ξ,
      ENNReal.ofReal (observableRisk T (channel D E) (.failure A) ε) ≤ ENNReal.ofReal (observableRisk T (channel D (netOracle A ep xp f)) (.failure A) ε)+z ∧
      ENNReal.ofReal (observableCost T (channel D E) ε U) ≤ ENNReal.ofReal (observableCost T (channel D (netOracle A ep xp f)) ε U)+(H+U:ℕ)*z := by
  obtain ⟨f,good⟩ := binned_net_assignment ep xp E
  exact ⟨f,observable_transfer T np hp _ _ (fun a => (good W o h r rp a).1) A ε U⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
