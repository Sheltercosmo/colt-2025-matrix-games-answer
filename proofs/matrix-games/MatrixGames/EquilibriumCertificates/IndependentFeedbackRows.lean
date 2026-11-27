import MatrixGames.EquilibriumCertificates.FiniteTableOracle

/-! Product identities for a finite oracle table with a distinguished overflow symbol. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
open MeasureTheory Function Set Finset
open scoped BigOperators ENNReal
noncomputable section
variable {n m : ℕ} {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

abbrev Blocks (n m : ℕ) (Y : Type*) (k : ℕ) := Fin k→Cell n m→Option Y
def rowLaw (ν : Cell n m→Measure (Option Y)) := Measure.pi ν
def blockLaw (ν : Cell n m→Measure (Option Y)) (k : ℕ) := Measure.pi (fun _ : Fin k => rowLaw ν)
instance rowLaw_probability (ν : Cell n m→Measure (Option Y)) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (rowLaw ν) := by dsimp [rowLaw]; infer_instance
instance blockLaw_probability (ν : Cell n m→Measure (Option Y)) [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) :
    IsProbabilityMeasure (blockLaw ν k) := by dsimp [blockLaw]; infer_instance

theorem first_cell (ν : Cell n m→Measure (Option Y)) [∀ i, IsProbabilityMeasure (ν i)] (q : Cell n m) :
    MeasurePreserving (fun v : Cell n m→Option Y => v q) (rowLaw ν) (ν q) := by
  classical
  refine ⟨measurable_pi_apply _,?_⟩
  ext S hs
  have mev : Measurable (fun v : Cell n m→Option Y => v q) := measurable_pi_apply q
  rw [Measure.map_apply mev hs]
  have eq : (fun v : Cell n m→Option Y => v q) ⁻¹' S=Set.pi univ (fun j => if j=q then S else Set.univ) := by
    ext v
    constructor
    · intro h j _; by_cases hj : j=q <;> simp_all
    · intro h; simpa using h q (Set.mem_univ _)
  simp [eq,rowLaw,Measure.pi_pi,apply_ite]

theorem head_tail (ν : Cell n m→Measure (Option Y)) [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) (q : Cell n m) :
    MeasurePreserving (fun b : Blocks n m Y (k+1) => (b 0 q,fun j => b (Fin.succ j))) (blockLaw ν (k+1))
      ((ν q).prod (blockLaw ν k)) := by
  have head := (first_cell ν q).prod (MeasurePreserving.id (blockLaw ν k))
  have split : MeasurePreserving (fun b : Blocks n m Y (k+1) => (b 0,fun j : Fin k => b j.succ))
      (blockLaw ν (k+1)) ((rowLaw ν).prod (blockLaw ν k)) := by
    simpa [blockLaw,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => rowLaw ν) 0)
  exact head.comp split

theorem fresh_integral (ν : Cell n m→Measure (Option Y)) [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) (q : Cell n m)
    (f : Option Y×Blocks n m Y k→ℝ) :
    (∫ b,f (b 0 q,fun j : Fin k => b j.succ) ∂blockLaw ν (k+1)) =
      ∑ y,(ν q).real {y}*(∫ b,f (y,b) ∂blockLaw ν k) := by
  have mf : Measurable f := measurable_of_countable _
  have mp := head_tail ν k q
  have eq := integral_map mp.measurable.aemeasurable (mf.aestronglyMeasurable (μ:=(blockLaw ν (k+1)).map _))
  rw [mp.map_eq] at eq
  rw [←eq,integral_prod _ Integrable.of_finite,integral_fintype _ Integrable.of_finite]
  rfl

def flatten {k : ℕ} (b : Blocks n m Y k) (s : Slots n m k) := b s.1 s.2

theorem flatten_law (ν : Cell n m→Measure (Option Y)) [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) :
    MeasurePreserving flatten (blockLaw ν k) (Measure.pi fun s : Slots n m k => ν s.2) := by
  have mf : Measurable (flatten (n:=n) (m:=m) (Y:=Y) (k:=k)) := measurable_of_countable _
  refine ⟨mf,(Measure.pi_eq fun S hs => ?_).symm⟩
  rw [Measure.map_apply mf (MeasurableSet.univ_pi hs)]
  have eq : flatten ⁻¹' Set.pi Set.univ S=Set.pi Set.univ (fun t : Fin k => Set.pi Set.univ
      (fun q : Cell n m => S (t,q))) := by
    ext b; simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,Prod.forall]; rfl
  simp [eq,blockLaw,rowLaw,Measure.pi_pi,Fintype.prod_prod_type]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
