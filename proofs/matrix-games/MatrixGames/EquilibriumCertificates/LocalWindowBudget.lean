import MatrixGames.EquilibriumCertificates.CauchyOracleResolution
import MatrixGames.EquilibriumCertificates.LocalAdaptationProfile
import MatrixGames.EquilibriumCertificates.PreliminaryScanLaw
import MatrixGames.EquilibriumCertificates.ReferenceOverflow

/-! # Uniform window control for one preliminary sample per cell -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
open MeasureTheory ProbabilityTheory Set Function FiniteChannel BlockContrast ObservationBins
open scoped NNReal ENNReal
noncomputable section
variable {n m H : ℕ}

theorem room_at_center {h : ℝ} (hp : 0<h) (J k : ℕ) {o a x : ℝ} (gap : |a-o|≤k*h)
    (inside : index a h x∈window J) : index o h x∈window (J+k) := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp inside
  change -(J:ℤ)≤⌊(x-a)/h⌋ at lo
  change ⌊(x-a)/h⌋≤(J:ℤ) at hi
  have l := (le_div_iff₀ hp).mp (Int.le_floor.mp lo)
  have u := (div_lt_iff₀ hp).mp (Int.floor_le_iff.mp hi)
  obtain ⟨a₁,a₂⟩ := abs_le.mp gap
  refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ((le_div_iff₀ hp).mpr ?_),Int.floor_le_iff.mpr ((div_lt_iff₀ hp).mpr ?_)⟩
  · push_cast at *; linarith
  · push_cast at *; linarith

theorem window_subset {o : Cell n m→ℝ} {h v : ℝ} (hp : 0<h) (J k : ℕ) (vroom : v≤k*h)
    {A : Matrix n m} (inBox : near o v A) :
    outside (H:=H) (window (J+k)) o h ⊆ outside (window J) (fun i => A i.1 i.2) h := by
  rintro w ⟨i,ov⟩
  exact ⟨i,fun ok => ov (room_at_center hp J k ((inBox i.2).trans vroom) ok)⟩

def insideScan (A : Matrix n m) (v : ℝ) : Set (Scan.Board n m) :=
  {x | near (fun i => ((Scan.rounded x i:ℤ):ℝ)) v A}

theorem insideScan_m (A : Matrix n m) (v : ℝ) : MeasurableSet (insideScan A v) := by
  change MeasurableSet {x : Scan.Board n m | ∀ i : Cell n m,|A i.1 i.2-((Scan.rounded x i:ℤ):ℝ)|≤v}
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (measurable_const.sub ((measurable_of_countable (fun z : ℤ => (z:ℝ))).comp (Scan.rounded_m.eval (a:=i)))).abs measurable_const

/-- Simultaneous success for the rounded one-sample center, without any
distributional hypothesis beyond the original sub-Gaussian proxy. -/
theorem scan_miss {A : Matrix n m} {c : ℝ≥0} (E : CellLaws A c) {s : ℝ} (sp : 0≤s) :
    Measure.pi E.marginal (insideScan A (s+1))ᶜ ≤ (n*m:ℕ)*ENNReal.ofReal (2*Real.exp (-s^2/(2*c))) := by
  letI (a : Cell n m) := E.probability a
  let G (i : Cell n m) := {x : Scan.Board n m | s < |x i-A i.1 i.2|}
  have sub : (insideScan A (s+1))ᶜ ⊆ ⋃ i,G i := by
    intro x hx; by_contra! h
    apply hx
    have close (i : Cell n m) : |x i-A i.1 i.2|≤s := le_of_not_gt (fun g => h (mem_iUnion.mpr ⟨i,g⟩))
    intro i
    have small : |x i-((Scan.rounded x i:ℤ):ℝ)|≤1 := by
      have lo := Int.floor_le (x i); have hi := Int.lt_floor_add_one (x i)
      change |x i-(⌊x i⌋:ℝ)|≤1
      rw [abs_of_nonneg (sub_nonneg.mpr lo)]; linarith
    exact (abs_sub_le _ (x i) _).trans (add_le_add (by simpa only [abs_sub_comm (A i.1 i.2)] using close i) small)
  have each (i : Cell n m) : Measure.pi E.marginal (G i)≤ENNReal.ofReal (2*Real.exp (-s^2/(2*c))) := by
    have ms : MeasurableSet {x : ℝ | s < |x-A i.1 i.2|} := measurableSet_lt measurable_const (measurable_id.sub_const _).abs
    exact ((eval_law E.marginal i).measure_preimage ms.nullMeasurableSet).le.trans (absolute_tail sp (E.proxy i))
  refine (measure_mono sub).trans ((measure_iUnion_le G).trans ?_)
  rw [tsum_fintype]
  exact (Finset.sum_le_sum fun i _ => each i).trans_eq (by simp [Cell,nsmul_eq_mul])

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
