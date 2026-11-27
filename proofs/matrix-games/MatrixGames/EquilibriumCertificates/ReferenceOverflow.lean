import MatrixGames.EquilibriumCertificates.ForwardFeedbackComparison

/-! # A finite integer window for the reference matrix

Outside the reference board the finite rule may always defer. At the
reference board a uniform sub-Gaussian tail estimate controls its price
under every admissible observation distribution.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set Function UniformSmoothing ObservationBins BlockContrast
open scoped NNReal ENNReal
noncomputable section
variable {n m H : ℕ} {A : Fin n→Fin m→ℝ} {η r h : ℝ}
local instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

def window (J : ℕ) := Finset.Icc (-(J:ℤ)) (J:ℤ)

theorem inside_grid (J : ℕ) (hp : 0<h) (o x : ℝ) (hx : |x-o|≤J*h) :
    index o h x∈window J := by
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_,Int.floor_le_iff.mpr ?_⟩
  · apply (le_div_iff₀ hp).mpr; push_cast; linarith
  · apply (div_lt_iff₀ hp).mpr; push_cast; linarith

theorem eval_law {ι : Type*} [Fintype ι] (μ : ι→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun x : ι→ℝ => x i) (Measure.pi μ) (μ i) := by
  classical
  refine ⟨measurable_pi_apply i,Measure.ext (fun s ms => ?_)⟩
  rw [Measure.map_apply (measurable_pi_apply i) ms]
  change Measure.pi μ (eval i ⁻¹' s) = _
  rw [←univ_pi_update_univ,Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ neq; simp [update_of_ne neq]
  · simp

theorem absolute_tail {μ : Measure ℝ} [IsProbabilityMeasure μ] {a v : ℝ} {c : ℝ≥0}
    (hn : 0≤v) (sg : HasSubgaussianMGF (fun x : ℝ => x-a) c μ) :
    μ {x | v < |x-a|} ≤ ENNReal.ofReal (2*Real.exp (-v^2/(2*c))) := by
  have plus := sg.measure_ge_le hn
  have minus := (scale_mgf sg (-1)).measure_ge_le hn
  simp only [sqNN,neg_sq,one_pow,NNReal.coe_mk,NNReal.coe_mul,one_mul,neg_one_mul] at minus
  have sub : {x : ℝ | v < |x-a|} ⊆ {x | v≤x-a} ∪ {x | v≤-(x-a)} := by
    intro x hx; change v < |x-a| at hx; rcases lt_abs.mp hx with hg|ng
    · exact Or.inl hg.le
    · exact Or.inr (by change v ≤ -(x-a); linarith)
  have b := (measureReal_mono (μ:=μ) sub).trans ((measureReal_union_le _ _).trans (add_le_add plus minus))
  simpa only [←two_mul,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal b

theorem outside_reference (E : CellLaws A (sqNN η)) (hr : 0<r) (hp : 0<h) (J H : ℕ) :
    jointLaw E r h H (outside (window J) (fun a => A a.1 a.2) h) ≤
      (H*n*m:ℕ)*ENNReal.ofReal (2*Real.exp (-((J:ℝ)*h)^2/(2*(η^2+r^2)))) := by
  let μ (t : Slots n m H) := smoothedLaw (E.marginal t.2) id r
  let ν := withinLaw n m H h
  let joint := jointLaw E r h H
  letI (t : Slots n m H) : IsProbabilityMeasure (μ t) := by letI := E.probability t.2; exact smoothed_probability measurable_id hr
  letI := jitter_probability (half_pos hp)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ((Measure.pi fun _ : Slots n m H => jitter (h/2)).prod seedLaw))
  have fst : MeasurePreserving Prod.fst joint (Measure.pi μ) := ⟨measurable_fst,by change ((Measure.pi μ).prod ν).map Prod.fst=_; simp⟩
  let bad (t : Slots n m H) := {w : JointInput n m H | (J:ℝ)*h < |w.1 t-A t.2.1 t.2.2|}
  have sub : outside (H:=H) (window J) (fun a => A a.1 a.2) h ⊆ ⋃ t,bad t := by
    rintro w ⟨t,err⟩
    exact mem_iUnion.mpr ⟨t,lt_of_not_ge (fun inRange => err (inside_grid J hp _ _ inRange))⟩
  have error_bound (t : Slots n m H) : joint (bad t) ≤ ENNReal.ofReal (2*Real.exp (-((J:ℝ)*h)^2/(2*(η^2+r^2)))) := by
    let mp := (eval_law μ t).comp fst
    have ms : MeasurableSet {x : ℝ | (J:ℝ)*h < |x-A t.2.1 t.2.2|} := measurableSet_lt measurable_const (measurable_id.sub_const _).abs
    have eq := mp.measure_preimage ms.nullMeasurableSet
    refine eq.le.trans ?_
    simpa [μ,sqNN] using absolute_tail (μ:=μ t) (a:=A t.2.1 t.2.2) (v:=(J:ℝ)*h) (by positivity) ((rawCells E hr).proxy t.2)
  refine (measure_mono sub).trans ((measure_iUnion_le bad).trans ?_)
  rw [tsum_fintype]
  exact (Finset.sum_le_sum fun t _ => error_bound t).trans_eq (by simp [Slots,Cell,Nat.mul_assoc,nsmul_eq_mul])

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
