import MatrixGames.EquilibriumCertificates.OrderedRingFeasibility
import MatrixGames.EquilibriumCertificates.FiniteWindowProbabilities
import MatrixGames.EquilibriumCertificates.FiniteOracleObjective

/-! The ordered-ring sentence for the actual smoothed finite noise experiment. -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment AdaptiveExperiment.FiniteChannel ObservationBins NoiseNet NoiseTables
open MeasureTheory Finset Set
open scoped ENNReal BigOperators
variable {n m : ℕ} {η ξ h r : ℚ}

def gridChannels (η ξ : ℚ) (W : Finset ℤ) (o : Cell n m→ℚ) (h r : ℚ) :
    Channels (Labels η ξ) (Cell n m→NetMember η ξ) W n m :=
  ⟨fun d c => mass (d c).1,fun d c => output (d c).1 η,o,fun _ j => j.1,h,r⟩

theorem gridChannels_valid (η ξ : ℚ) (W : Finset ℤ) (o : Cell n m→ℚ) (hp : 0<h) (rp : 0<r) :
    (gridChannels η ξ W o h r).Valid := by
  refine ⟨fun j c i => ?_,fun j c => (Finset.mem_filter.mp (j c).property).2.1,
    fun _ => Subtype.val_injective,hp,rp⟩
  unfold gridChannels mass
  positivity

theorem symbol_evaluation (ep : 0<η) (xp : 0<ξ) (W : Finset ℤ) (o : Cell n m→ℚ)
    (hp : 0<h) (rp : 0<r) (d : Cell n m→NetMember η ξ) (a : Cell n m)
    (A : Fin n→Fin m→ℝ) (y : Option W) :
    (channelLaw (gridChannels η ξ W o h r) d a (A a.1 a.2)).real {y} =
    (symbolLaw (gridEncoder W (fun b => (o b:ℝ)) h r (Rat.cast_pos.mpr rp)) (netOracle A ep xp d) a).real {y} := by
  let D := gridChannels η ξ W o h r
  let v (_ : Unit) := A a.1 a.2
  rw [←show (variableAt ()).eval v=A a.1 a.2 from rfl,
      ←eval_channelCircuit D (gridChannels_valid η ξ W o hp rp) d a (variableAt ()) v y]
  have eq (j : W) : (symbolCircuit D d a (variableAt ()) j).eval v =
      netFraction (d a) (A a.1 a.2) (o a) h r j := by
    simp [symbolCircuit,eval_sumArray,Circuit.eval,Term.eval,eval_overlap,D,gridChannels,netFraction,edge,variableAt,v]
  cases y with
  | some j => exact (eq j).trans (retained_probability ep xp d W (fun b => (o b:ℝ))
      (Rat.cast_pos.mpr hp) (Rat.cast_pos.mpr rp) a j).symm
  | none =>
    rw [overflow_probability ep xp d W (fun b => (o b:ℝ)) (Rat.cast_pos.mpr hp) (Rat.cast_pos.mpr rp)]
    simp only [channelCircuit,difference,Circuit.eval,eval_scalar,Rat.cast_one,eval_sumArray,eq,sub_eq_add_neg]

theorem physical_observations (ep : 0<η) (xp : 0<ξ) (W : Finset ℤ) (o : Cell n m→ℚ)
    (hp : 0<h) (rp : 0<r) (d : Cell n m→NetMember η ξ) (A : Fin n→Fin m→ℝ) (H : ℕ) :
    observations (gridChannels η ξ W o h r) d A H =
      channel (gridEncoder W (fun a => (o a:ℝ)) h r (Rat.cast_pos.mpr rp)) (netOracle A ep xp d) := by
  classical
  funext s
  let μ := channelLaw (gridChannels η ξ W o h r) d s.2 (A s.2.1 s.2.2)
  let ν := symbolLaw (gridEncoder W (fun a => (o a:ℝ)) h r (Rat.cast_pos.mpr rp)) (netOracle A ep xp d) s.2
  letI : IsProbabilityMeasure μ := channelLaw_probability _ (gridChannels_valid η ξ W o hp rp) _ _ _
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  change μ=ν
  apply Measure.ext_of_singleton
  intro y
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
    (symbol_evaluation ep xp W o hp rp d s.2 A y)

/-- Executable construction from rational parameters, including enumeration of
every independent assignment of screened noise laws to the cells. -/
def physicalQuery (η ξ : ℚ) (W : Finset ℤ) (o : Cell n m→ℚ) (h r : ℚ) (N H U : ℕ)
    (A : Fin n→Fin m→ℚ) (ε α c : ℚ) :=
  query (gridChannels η ξ W o h r) N H A ε α U c

/-- Exact two-block ordered-ring semantics of the operational finite problem.
The universal board variable is unrestricted and the bounds use the physical oracle law. -/
theorem physical_feasibility_iff (ep : 0<η) (xp : 0<ξ) (W : Finset ℤ) (o : Cell n m→ℚ)
    (hp : 0<h) (rp : 0<r) (N H U : ℕ) (A : Fin n→Fin m→ℚ) (ε α c : ℚ) (cp : 0≤c) :
    let E := gridEncoder W (fun a => (o a:ℝ)) h r (Rat.cast_pos.mpr rp)
    (physicalQuery η ξ W o h r N H U A ε α c).TrueInReal ↔ ∃ T : Public (Cell n m) W n m N H,
      physicalGood T E ep xp ε α ∧ physicalPrice T E ep xp (fun i j => (A i j:ℝ)) ε U ≤ ENNReal.ofReal c := by
  dsimp only
  rw [physicalQuery,feasibility_iff _ (gridChannels_valid η ξ W o hp rp)]
  apply exists_congr
  intro T
  simp only [acceptable,physical_observations ep xp W o hp rp,physicalPrice,iSup_le_iff,
    ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr cp),physicalGood,Rat.cast_natCast]
  constructor
  · intro h
    exact ⟨fun B d => (h B d).2,fun d => (h (fun _ _ => 0) d).1⟩
  · rintro ⟨g,money⟩ B d
    exact ⟨money d,g B d⟩

end GameUniqueness.EquilibriumCertificates.OrderedRing
