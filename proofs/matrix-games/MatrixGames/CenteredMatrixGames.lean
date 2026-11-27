import MatrixGames.SymmetricMatrixGameTheorem
import MatrixGames.AffineGameValue

/-! Centering at an arbitrary point, with the same two optimal faces on every
realization and the actual centered minimax value. -/
namespace GameUniqueness.CenteredGame
open MeasureTheory Real

noncomputable def center (μ : Measure ℝ) (m : ℝ) := μ.map (fun x => x-m)
instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ) : IsProbabilityMeasure (center μ m) :=
  isProbabilityMeasure_map (measurable_id.sub_const m).aemeasurable

theorem board_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ) (N : ℕ) :
    MeasurePreserving (fun A : Fin N → Fin N → ℝ => fun j i => A j i-m)
      (iidColumns μ N) (iidColumns (center μ m) N) :=
  measurePreserving_pi _ _ (fun _ : Fin N => measurePreserving_pi _ _
    (fun _ : Fin N => (show MeasurePreserving (fun x : ℝ => x-m) μ (center μ m) from
      ⟨measurable_id.sub_const m,rfl⟩)))

theorem value_faces {N : ℕ} (hN : 0<N) (A : Fin N → Fin N → ℝ) (m : ℝ) (p q : Fin N → ℝ) :
    boardValue hN (fun j i => A j i-m)=boardValue hN A-m ∧
    (RowOptimalAt (fun i j => A j i-m) (boardValue hN A-m) p ↔
      RowOptimalAt (fun i j => A j i) (boardValue hN A) p) ∧
    (ColOptimalAt (fun i j => A j i-m) (boardValue hN A-m) q ↔
      ColOptimalAt (fun i j => A j i) (boardValue hN A) q) := by
  exact ⟨by simpa [sub_eq_add_neg] using boardValue_affine hN A 1 (-m) zero_le_one,
    by simpa [sub_eq_add_neg] using optimal_affine (fun i j => A j i) 1 (-m) zero_lt_one (boardValue hN A) p q⟩

/-- Starting with the uncentered payoff law, use its symmetry center and
centered second moment directly. -/
theorem of_symmetric (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ)
    (sym : MeasurePreserving (fun x : ℝ => 2*m-x) μ μ)
    (h₂ : Integrable (fun x : ℝ => (x-m)^2) μ) (nz : μ ≠ Measure.dirac m) :
    IidTheory.Conclusions (center μ m) (sqrt (∫ x : ℝ, (x-m)^2 ∂μ)) := by
  let ν := center μ m
  have p : MeasurePreserving (fun x : ℝ => x-m) μ ν := ⟨measurable_id.sub_const m,rfl⟩
  have refl : MeasurePreserving (fun x : ℝ => -x) ν ν := by
    refine ⟨measurable_neg,?_⟩
    rw [←p.map_eq,Measure.map_map measurable_neg p.measurable]
    calc
      _ = μ.map ((fun x : ℝ => x-m) ∘ (fun x : ℝ => 2*m-x)) := by congr 1; funext x; dsimp; ring
      _ = _ := by rw [←Measure.map_map p.measurable sym.measurable,sym.map_eq]
  have back : MeasurePreserving (fun x : ℝ => x+m) ν μ := by
    refine ⟨measurable_id.add_const m,?_⟩
    rw [←p.map_eq,Measure.map_map (show Measurable (fun x : ℝ => x+m) by fun_prop) p.measurable]
    simpa [Function.comp_def] using (Measure.map_id (μ:=μ))
  have ne : ν ≠ Measure.dirac 0 := by
    intro q
    apply nz
    rw [←back.map_eq,q,Measure.map_dirac back.measurable]
    simp
  have hm : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  have h := IidTheory.of_nondegenerate ν refl ((p.integrable_comp hm.aestronglyMeasurable).mp h₂) ne
  have vr : ProbabilityTheory.variance id ν = ∫ x : ℝ,(x-m)^2 ∂μ := by
    rw [ProbabilityTheory.variance_def' ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
      ((p.integrable_comp hm.aestronglyMeasurable).mp h₂))]
    change (∫ x : ℝ,x^2 ∂ν) - (∫ x : ℝ,x ∂ν)^2 = _
    rw [PayoffLaws.mean_zero ν refl,zero_pow (by decide : 2≠0),sub_zero]
    rw [←p.map_eq,integral_map p.measurable.aemeasurable hm.aestronglyMeasurable]
  rw [←vr]
  exact h.2

end GameUniqueness.CenteredGame
