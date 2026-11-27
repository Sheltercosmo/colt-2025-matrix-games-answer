import MatrixGames.GordonMatrixProcesses
import MatrixGames.BinomialSingularityTransform

/-! Removing the auxiliary scalar in the expectation comparison costs
at most the first absolute moment of a single standard Gaussian. -/
namespace GameUniqueness.GordonGame
open MeasureTheory ProbabilityTheory GaussianCopy Gordon Residual SmoothMinimax
open scoped BigOperators
variable {R C I J : Type*} [Fintype R] [Fintype C] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem minmax_shift_bound (f g : I → J → ℝ) (d : ℝ) (h : ∀ i j, f i j≤g i j+d) :
    finiteMinMax f ≤ finiteMinMax g+d := by
  obtain ⟨i,_,ei⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => Finset.univ.sup' Finset.univ_nonempty (g i))
  obtain ⟨j,_,ej⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (f i)
  have a := Finset.inf'_le (fun i => Finset.univ.sup' Finset.univ_nonempty (f i)) (Finset.mem_univ i)
  exact ((a.trans_eq ej).trans (h i j)).trans
    (add_le_add_right ((Finset.le_sup' (g i) (Finset.mem_univ j)).trans_eq ei.symm) _)

theorem integrable_minmax {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → I → J → ℝ) (hm : Measurable f) (hi : ∀ i j, Integrable (fun z => f z i j) P) :
    Integrable (fun z => finiteMinMax (f z)) P := by
  have hs : Integrable (fun z => size (f z)) P :=
    integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => (hi i j).abs))
  apply hs.mono' (minmax_continuous.measurable.comp hm).aestronglyMeasurable
  apply ae_of_all
  intro z
  obtain ⟨i,_,ei⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => Finset.univ.sup' Finset.univ_nonempty (f z i))
  obtain ⟨j,_,ej⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (f z i)
  change |finiteMinMax (f z)| ≤ _
  rw [show finiteMinMax (f z)=f z i j from ei.trans ej]; exact coord_le_size .. 

noncomputable def gaussianScalarCost := ∫ z : ℝ, |z| ∂γ

theorem matrix_without_scalar (w : I → C → ℝ) (y : J → R → ℝ) (offset : I → J → ℝ)
    (hw : ∀ i, length₂ (w i)≤1) (hy : ∀ j, length₂ (y j)≤1) :
    (∫ g, finiteMinMax (fun i j => offset i j +
      (∑ r, g (Sum.inl r)*(length₂ (w i)*y j r)) +
      (∑ c, g (Sum.inr c)*(length₂ (y j)*w i c))) ∂board (R ⊕ C)) ≤
    (∫ z, finiteMinMax (fun i j => offset i j +
      ∑ r, ∑ c, z (r,c)*(y j r*w i c)) ∂board (R×C)) + gaussianScalarCost := by
  let P := board ((R×C) ⊕ Unit)
  let M := fun (z : R×C → ℝ) i j => offset i j + ∑ r, ∑ c, z (r,c)*(y j r*w i c)
  let L := fun (g : (R×C) ⊕ Unit → ℝ) k => g (Sum.inl k)
  let z₀ := fun (g : (R×C) ⊕ Unit → ℝ) => g (Sum.inr ())
  let F := fun g i j => M (L g) i j + z₀ g*(length₂ (w i)*length₂ (y j))
  have pr : MeasurePreserving L P (board (R×C)) :=
    TieRates.iid_restrict γ ⟨Sum.inl,Sum.inl_injective⟩
  have ps : MeasurePreserving z₀ P γ := iid_coordinate γ _
  have G : Integrable id γ := gamma_three.integrable (by norm_num)
  have zI : Integrable z₀ P := ps.integrable_comp measurable_id.aestronglyMeasurable |>.2 G
  have hm : Measurable M := by dsimp [M]; fun_prop
  have components i j : Integrable (fun z => M z i j) (board (R×C)) := by
    refine (integrable_const _).add (integrable_finset_sum _ fun r _ => integrable_finset_sum _ fun c _ => ?_)
    exact ((iid_coordinate γ (r,c)).integrable_comp measurable_id.aestronglyMeasurable |>.2 G).mul_const _
  have fi := integrable_minmax _ M hm components
  have Lf : Integrable (fun g => finiteMinMax (M (L g))) P :=
    (pr.integrable_comp (minmax_continuous.measurable.comp hm).aestronglyMeasurable).2 fi
  have mf : Measurable F := by dsimp [F,M,L,z₀]; fun_prop
  have fi' := integrable_minmax P F mf (fun i j =>
    ((pr.integrable_comp (components i j).aestronglyMeasurable).2 (components i j)).add (zI.mul_const _))
  have bnd (g) : finiteMinMax (F g) ≤ finiteMinMax (M (L g))+|z₀ g| := by
    apply minmax_shift_bound
    intro i j
    apply add_le_add_left
    have b := mul_le_mul (hw i) (hy j) (Real.sqrt_nonneg _) zero_le_one
    have h := mul_le_mul_of_nonneg_left b (abs_nonneg (z₀ g))
    simpa only [one_mul,mul_one] using
      (mul_le_mul_of_nonneg_right (le_abs_self (z₀ g)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans h
  have H := integral_mono fi' (Lf.add zI.abs) bnd
  simp only [Pi.add_apply] at H
  rw [integral_add Lf zI.abs] at H
  have mp : (∫ g, finiteMinMax (M (L g)) ∂P) = ∫ z, finiteMinMax (M z) ∂board (R×C) := by
    rw [←pr.map_eq]
    exact (integral_map (f := fun z => finiteMinMax (M z)) pr.measurable.aemeasurable
      (minmax_continuous.measurable.comp hm).aestronglyMeasurable).symm
  have sp : (∫ g, |z₀ g| ∂P)=gaussianScalarCost := by
    rw [gaussianScalarCost,←ps.map_eq,integral_map ps.measurable.aemeasurable continuous_abs.aestronglyMeasurable]
  exact (matrix_auxiliary w y offset).trans (H.trans_eq (congrArg₂ (·+·) mp sp))

end GameUniqueness.GordonGame
