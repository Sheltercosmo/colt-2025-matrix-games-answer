import MatrixGames.EquilibriumCertificates.AdaptiveExperiment

/-! # Independence of finite disjoint observation blocks -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open ProbabilityTheory MeasureTheory Set Function
open scoped ENNReal
noncomputable section

/-- Grouping disjoint finite subsets of an independent family preserves
mutual independence after any coordinatewise measurable transformation. -/
theorem independent_finite_blocks {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq I] [DecidableEq J] (X : J → Ω → ℝ)
    (mX : ∀ i,Measurable (X i)) (ind : iIndepFun X μ) (block : I → Finset J)
    (disjoint : Pairwise (Disjoint on block)) (f : (i : I) → (block i → ℝ) → ℝ)
    (mf : ∀ i,Measurable (f i)) : iIndepFun (fun i ω => f i (fun j => X j.1 ω)) μ := by
  classical
  let Y (i : I) (ω : Ω) := f i (fun j => X j.1 ω)
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s B
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s notin ih =>
    intro mB
    have mi := mB i (Finset.mem_insert_self _ _)
    have ms j (hj : j∈s) := mB j (Finset.mem_insert_of_mem hj)
    let T := s.biUnion block
    have inj (j : I) (hj : j∈s) (k : block j) : (k:J)∈T := Finset.mem_biUnion.mpr ⟨j,hj,k.2⟩
    have dj : Disjoint (block i) T := Finset.disjoint_left.mpr (by
      rintro j hj ht
      obtain ⟨d,hd,eq⟩ := Finset.mem_biUnion.mp ht
      exact Finset.disjoint_left.mp (disjoint (show i≠d from fun h => notin (h ▸ hd))) hj eq)
    let V : Set (T → ℝ) := {x | ∀ j : s,f j (fun k => x ⟨k,inj j j.2 k⟩)∈B j}
    have mv : MeasurableSet V := by
      simp only [V,Set.setOf_forall]
      exact MeasurableSet.iInter fun j : s =>
        ((mf j).comp (measurable_pi_lambda _ fun k => measurable_pi_apply (⟨k,inj j j.2 k⟩ : T))) (ms j j.2)
    let U := f i ⁻¹' B i
    have mu : MeasurableSet U := mf i mi
    have h := indepFun_iff_measure_inter_preimage_eq_mul.mp (ind.indepFun_finset _ _ dj mX) U V mu mv
    have eq : (fun ω : Ω => fun j : T => X j.1 ω) ⁻¹' V = ⋂ j∈s, Y j ⁻¹' B j := by
      ext ω; simp [V,Y]
    rw [eq] at h
    have equality : (⋂ j∈insert i s,Y j ⁻¹' B j) = Y i ⁻¹' B i ∩ (⋂ j∈s,Y j ⁻¹' B j) := by
      ext ω; simp [and_assoc]
    change μ (⋂ j∈insert i s,Y j ⁻¹' B j) = _
    rw [equality, Finset.prod_insert notin,←ih ms]
    exact h

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

