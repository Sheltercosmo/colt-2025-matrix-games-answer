import MatrixGames.EquilibriumCertificates.LatticeProgramExecution
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Independent bin observations reproduce the lattice policy charges -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Finset Topology Function FiniteExperiment FiniteExperiment.Lattice
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m : ℕ}

abbrev BinEnvironment (n m : ℕ) := Lattice.Environment (Cell n m) ℤ (SimplexReport n m)

def integerLaw (E : BinEnvironment n m) (q : Cell n m) : Measure ℤ :=
  ∑ y∈E.bins q,(E.prob q y:ℝ≥0∞) • Measure.dirac y

instance integerProbability (E : BinEnvironment n m) (q : Cell n m) : IsProbabilityMeasure (integerLaw E q) where
  measure_univ := by
    simp only [integerLaw,Measure.coe_finset_sum,Finset.sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_univ _),smul_eq_mul,mul_one]
    exact_mod_cast E.total q

abbrev BinRow (n m : ℕ) := Cell n m→ℤ

def rowLaw (E : BinEnvironment n m) : Measure (BinRow n m) := Measure.pi (integerLaw E)

instance rowProbability (E : BinEnvironment n m) : IsProbabilityMeasure (rowLaw E) := by
  unfold rowLaw; infer_instance

def binBlocks (E : BinEnvironment n m) (k : ℕ) : Measure (Fin k→BinRow n m) := Measure.pi (fun _ => rowLaw E)

instance blocksProbability (E : BinEnvironment n m) (k : ℕ) : IsProbabilityMeasure (binBlocks E k) := by
  haveI : ∀ _ : Fin k, IsProbabilityMeasure (rowLaw E) := fun _ => rowProbability E
  exact Measure.pi.instIsProbabilityMeasure (fun _ : Fin k => rowLaw E)

theorem row_eval (E : BinEnvironment n m) (q : Cell n m) :
    MeasurePreserving (fun v : BinRow n m => v q) (rowLaw E) (integerLaw E q) := by
  classical
  refine ⟨measurable_pi_apply _,?_⟩
  ext S hs
  have mev : Measurable (fun v : BinRow n m => v q) := measurable_pi_apply q
  rw [Measure.map_apply mev hs]
  have eq : (fun v : BinRow n m => v q) ⁻¹' S=Set.pi Set.univ (fun a : Cell n m => if a=q then S else Set.univ) := by
    ext v; constructor
    · intro h a _; by_cases ha : a=q <;> simp_all
    · intro h; simpa using h q (Set.mem_univ _)
  simp [eq,rowLaw,Measure.pi_pi,apply_ite]

def splitBlocks {k : ℕ} (b : Fin (k+1)→BinRow n m) := (b 0,fun i : Fin k => b i.succ)

theorem split_blocks_law (E : BinEnvironment n m) (k : ℕ) :
    MeasurePreserving splitBlocks (binBlocks E (k+1)) ((rowLaw E).prod (binBlocks E k)) := by
  simpa [splitBlocks,binBlocks,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv] using
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => rowLaw E) 0)

theorem integer_integral (E : BinEnvironment n m) (q : Cell n m) (f : ℤ→ℝ≥0∞) :
    ∫⁻ y,f y ∂integerLaw E q=∑ y∈E.bins q,(E.prob q y:ℝ≥0∞)*f y := by
  rw [integerLaw,lintegral_finset_sum_measure]
  apply sum_congr rfl; intro y _
  rw [lintegral_smul_measure,lintegral_dirac]
  rfl

/-- Reading the queried cell of the first fresh time slice and keeping the
rest of the tape is exactly the product experiment used by backward induction. -/
theorem fresh_bin_integral (E : BinEnvironment n m) (k : ℕ) (q : Cell n m)
    (f : ℤ × (Fin k→BinRow n m)→ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ b,f (b 0 q,fun j : Fin k => b j.succ) ∂binBlocks E (k+1)) =
      ∑ y∈E.bins q,(E.prob q y:ℝ≥0∞)*∫⁻ b,f (y,b) ∂binBlocks E k := by
  let run : BinRow n m × (Fin k→BinRow n m) → ℝ≥0∞ := fun z => f (z.1 q,z.2)
  have mr : Measurable run := mf.comp (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
  have reset := (split_blocks_law E k).lintegral_comp mr
  change (∫⁻ x,run (splitBlocks x) ∂binBlocks E (k+1))=_
  rw [reset,lintegral_prod _ mr.aemeasurable]
  let g := fun y : ℤ => ∫⁻ b,f (y,b) ∂binBlocks E k
  have mg : Measurable g := measurable_of_countable g
  exact ((row_eval E q).lintegral_comp mg).trans (integer_integral E q g)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
