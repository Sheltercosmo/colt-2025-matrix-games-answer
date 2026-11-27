import MatrixGames.EquilibriumCertificates.AdaptiveExperimentStability
import MatrixGames.EquilibriumCertificates.CalibratedObservationExperiment
import MatrixGames.EquilibriumCertificates.UniformBinReconstruction
import MatrixGames.EquilibriumCertificates.FiniteChannelRealization

/-! # Stability across a finite table of potential observations

One-observation test discrepancies add over a finite product. Applying the
bound to all cells at all potential times compares every measurable program
simultaneously, including programs with a private seed and overflow deferral.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set UniformSmoothing ObservationBins BlockContrast
open scoped NNReal ENNReal
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem push_test {μ ν : Measure X} {d : ℝ≥0∞} (h : TestBound μ ν d)
    {f : X→Y} (mf : Measurable f) : TestBound (μ.map f) (ν.map f) d := by
  intro g mg bound
  simpa only [lintegral_map mg mf] using h (g ∘ f) (mg.comp mf) (fun x => bound (f x))

theorem product_test {μ ν : Measure X} {ρ σ : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    {d e : ℝ≥0∞} (h : TestBound μ ν d) (k : TestBound ρ σ e) :
    TestBound (μ.prod ρ) (ν.prod σ) (d+e) := by
  intro f mf bound
  let g (x : X) := ∫⁻ y,f (x,y) ∂σ
  have mg : Measurable g := mf.lintegral_prod_right'
  have bg x : g x ≤ 1 := (lintegral_mono (fun y => bound (x,y))).trans_eq (by simp)
  have point x := k (fun y => f (x,y)) (mf.comp (measurable_const.prodMk measurable_id))
    (fun y => bound (x,y))
  rw [lintegral_prod _ mf.aemeasurable,lintegral_prod _ mf.aemeasurable]
  calc
    _ ≤ ∫⁻ x,g x+e ∂μ := lintegral_mono point
    _ = (∫⁻ x,g x ∂μ)+e := by rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ _ := (add_le_add_right (h g mg bg) e).trans_eq (add_assoc ..)

theorem tensor_test (ι : Type*) [Fintype ι] (μ ν : ι→Measure X)
    [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    {d : ℝ≥0∞} (h : ∀ i, TestBound (μ i) (ν i) d) :
    TestBound (Measure.pi μ) (Measure.pi ν) (Fintype.card ι*d) := by
  classical
  revert μ ν
  refine Fintype.induction_empty_option (P:=fun α _ => ∀ (μ ν : α→Measure X) [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)], (∀ i,TestBound (μ i) (ν i) d) → TestBound (Measure.pi μ) (Measure.pi ν) (Fintype.card α*d)) ?_ ?_ ?_ ι
  · intro α β _ e ih μ ν _ _ oneStep
    letI := Fintype.ofEquiv β e.symm
    letI (i:α) : IsProbabilityMeasure ((fun j => μ (e j)) i) := inferInstanceAs (IsProbabilityMeasure (μ _))
    letI (i:α) : IsProbabilityMeasure ((fun j => ν (e j)) i) := inferInstanceAs (IsProbabilityMeasure (ν _))
    have pre := ih (fun j => μ (e j)) (fun j => ν (e j)) (fun j => oneStep (e j))
    have transport := push_test pre (MeasurableEquiv.piCongrLeft (fun _ : β => X) e).measurable
    simpa only [Measure.pi_map_piCongrLeft,Fintype.card_congr e] using transport
  · intro μ ν _ _ _
    have eq : μ=ν := funext fun i => PEmpty.elim i
    subst ν
    intro g mg bound; simp
  · intro α _ ih μ ν _ _ oneStep
    have hs := ih (fun j => μ (some j)) (fun j => ν (some j)) (fun j => oneStep (some j))
    have sum := product_test hs (oneStep none)
    have transfer := push_test sum (MeasurableEquiv.piOptionEquivProd (fun _ : Option α => X)).symm.measurable
    simpa only [Measure.pi_map_piOptionEquivProd,Fintype.card_option,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using transfer

local instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

/-- Each observation costs h/r from uniform bin reconstruction and r/(2η)
from restoring the original sub-Gaussian proxy. The complete comparison
therefore costs H n m copies of their sum, independently of the true board. -/
theorem reconstructed_prefix_test {n m : ℕ} {A : Fin n→Fin m→ℝ} {η r h : ℝ}
    (E : CellLaws A (sqNN η)) (hr : 0<r) (small : r<η) (hp : 0<h)
    (o : Cell n m→ℝ) (H : ℕ) :
    TestBound
      ((Measure.pi fun t : Slots n m H => reconstructedLaw (E.marginal t.2) id (o t.2) h r).prod seedLaw)
      ((Measure.pi fun t : Slots n m H => (admissibleCells E hr small).marginal t.2).prod seedLaw)
      ((H*n*m:ℕ)*(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*η)))) := by
  let ρ (t : Slots n m H) := reconstructedLaw (E.marginal t.2) id (o t.2) h r
  let σ (t : Slots n m H) := (admissibleCells E hr small).marginal t.2
  letI (t : Slots n m H) : IsProbabilityMeasure (σ t) := (admissibleCells E hr small).probability t.2
  letI (t : Slots n m H) : IsProbabilityMeasure (ρ t) := by
    letI := E.probability t.2
    letI := smoothed_probability (μ:=E.marginal t.2) measurable_id hr
    exact smoothed_probability (midpoint_measurable (o t.2) h) (half_pos hp)
  have oneStep (t : Slots n m H) := by
    letI := E.probability t.2
    exact (reconstructed_test_bounds (μ:=E.marginal t.2) measurable_id (o t.2) hp hr).1
  have htot (t : Slots n m H) : TestBound (ρ t) (σ t) (ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*η))) := by
    intro f mf bound
    letI := E.probability t.2
    change (∫⁻ x,f x ∂ρ t) ≤ (∫⁻ x,f x ∂smoothedLaw (E.marginal t.2) (contracted (A t.2.1 t.2.2) (contraction η r)) r)+(ENNReal.ofReal (h/r)+ENNReal.ofReal (r/(2*η)))
    exact ((oneStep t) f mf bound).trans ((add_le_add_right ((raw_to_contracted hr small (E.proxy t.2)) f mf bound) _).trans_eq (by rw [add_right_comm,add_assoc]))
  have ht := tensor_test (Slots n m H) ρ σ htot
  have output := product_test ht (show TestBound seedLaw seedLaw 0 from fun _ _ _ => by simp)
  simpa [Slots,Cell,Nat.mul_assoc,ρ,σ] using output

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
