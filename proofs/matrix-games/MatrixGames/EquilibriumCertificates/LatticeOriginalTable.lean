import MatrixGames.EquilibriumCertificates.LatticeDataEvaluation

/-! # Direct game costs and errors under the product law of observable bins -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Finset Topology FiniteExperiment FiniteExperiment.Lattice
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m : ℕ}

def flattenBlocks {H : ℕ} (b : Fin H→BinRow n m) (i : Slots n m H) : Option ℤ := some (b i.1 i.2)

def optionBins (E : BinEnvironment n m) (q : Cell n m) : Measure (Option ℤ) := (integerLaw E q).map some

instance optionProbability (E : BinEnvironment n m) (q : Cell n m) : IsProbabilityMeasure (optionBins E q) :=
  MeasureTheory.isProbabilityMeasure_map some_m.aemeasurable

def arrayLaw (E : BinEnvironment n m) (H : ℕ) : Measure (Slots n m H→Option ℤ) := Measure.pi fun i => optionBins E i.2

theorem flatten_blocks_law (E : BinEnvironment n m) (H : ℕ) :
    MeasurePreserving flattenBlocks (binBlocks E H) (arrayLaw E H) := by
  haveI : ∀ i : Slots n m H,IsProbabilityMeasure (optionBins E i.2) := fun i => optionProbability E i.2
  have mf : Measurable (flattenBlocks (n:=n) (m:=m) (H:=H)) :=
    measurable_pi_lambda _ fun i => some_m.comp ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1))
  refine ⟨mf,(Measure.pi_eq fun S hs => ?_).symm⟩
  rw [Measure.map_apply mf (MeasurableSet.univ_pi hs)]
  have eq : flattenBlocks ⁻¹' Set.pi Set.univ S=Set.pi Set.univ (fun t : Fin H => Set.pi Set.univ
      (fun q : Cell n m => some ⁻¹' S (t,q))) := by
    ext b
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,Prod.forall]
    rfl
  rw [eq,binBlocks,Measure.pi_pi]
  simp only [rowLaw,Measure.pi_pi,Fintype.prod_prod_type,optionBins,Measure.map_apply some_m (hs _)]

def rawPrice (A : Fin n→Fin m→ℝ) (ε : ℝ) (err : Bool) (v : ℕ×Option (Answer n m)) : ℝ≥0∞ :=
  if err then (directBad A ε).indicator (fun _ => 1) v else v.1

theorem rawPrice_m (A : Fin n→Fin m→ℝ) (ε : ℝ) (err : Bool) : Measurable (rawPrice A ε err) := by
  cases err
  · exact (measurable_of_countable (f:=fun t : ℕ => (t:ℝ≥0∞))).comp measurable_fst
  · exact measurable_const.indicator (directBad_m A ε)

theorem tablePrice_eq (G : BinnedGame n m) (ε : ℝ) (err : Bool) (v : ℕ×Option (SimplexReport n m)) :
    rawPrice G.board ε err (v.1,v.2.map asAnswer)=recordPrice (G.experiment ε) err v := by
  classical
  rcases v with ⟨t,(_|x)⟩
  · cases err <;> simp [rawPrice,recordPrice,directBad,Set.indicator_apply]
  · by_cases good : Good G.board ε x.1.val x.2.val <;> cases err <;>
      simp [rawPrice,recordPrice,directBad,asAnswer,BinnedGame.experiment,good,Set.indicator_apply]

/-- Integrating the actual program record on a genuine independent bin table
reproduces exactly the query count or direct risk of the compact policy law. -/
theorem direct_table_integral (G : BinnedGame n m) (ε : ℝ) (err : Bool) (H : ℕ)
    (μ : ProbabilityMeasure (GamePlan n m)) :
    (∫⁻ z,rawPrice G.board ε err (lastRecord (planProgram H) H z.2 z.1)
      ∂(arrayLaw (G.experiment ε) H).prod (μ:Measure (GamePlan n m))) =
        chargeLaw err (G.experiment ε) H [] Set.univ μ := by
  let E := G.experiment ε
  have closed : IsClosed E.good := compact_report_good G.board ε
  haveI : ∀ i : Slots n m H,IsProbabilityMeasure (optionBins E i.2) := fun i => optionProbability E i.2
  haveI : IsProbabilityMeasure (arrayLaw E H) := Measure.pi.instIsProbabilityMeasure (fun i : Slots n m H => optionBins E i.2)
  have mf := (rawPrice_m G.board ε err).comp (lastRecord_m (planProgram (n:=n) (m:=m) H) H)
  change Measurable (fun z : (Slots n m H→Option ℤ)×GamePlan n m => rawPrice G.board ε err (lastRecord (planProgram H) H z.2 z.1)) at mf
  change (∫⁻ z,rawPrice G.board ε err (lastRecord (planProgram H) H z.2 z.1) ∂(arrayLaw E H).prod _) = _
  rw [lintegral_prod_symm _ mf.aemeasurable,chargeLaw_integral err E closed H [] _ MeasurableSet.univ]
  apply lintegral_congr; intro p
  have section_m : Measurable (fun b => rawPrice G.board ε err (lastRecord (planProgram H) H p b)) :=
    mf.comp (measurable_id.prodMk measurable_const)
  rw [←(flatten_blocks_law E H).lintegral_comp section_m,dirac_charge err E closed p H [] _ MeasurableSet.univ,
    if_pos (Set.mem_univ _)]
  apply Eq.trans _ (sample_price_integral E err p H [])
  apply lintegral_congr; intro b
  rw [show lastRecord (planProgram H) H p (flattenBlocks b)=_ from program_on_blocks H p b]
  exact tablePrice_eq G ε err _

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
