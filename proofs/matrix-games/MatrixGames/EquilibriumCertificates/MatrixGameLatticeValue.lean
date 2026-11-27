import MatrixGames.EquilibriumCertificates.CompetitiveLatticeDuality
import MatrixGames.EquilibriumCertificates.PointwiseConfidenceContinuity
import MatrixGames.EquilibriumCertificates.PairedActionCoverage

/-! # The finite-prior level formula for the original matrix-game denominators -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open FiniteExperiment FiniteExperiment.Lattice MeasureTheory Set Topology
open scoped NNReal ENNReal BigOperators
noncomputable section

abbrev SimplexReport (n m : ℕ) := ↥(stdSimplex ℝ (Fin n)) × ↥(stdSimplex ℝ (Fin m))

instance simplexReportNonempty {n m : ℕ} [NeZero n] [NeZero m] : Nonempty (SimplexReport n m) := by
  have pure (s : ℕ) [NeZero s] : Nonempty ↥(stdSimplex ℝ (Fin s)) := by
    refine ⟨⟨(fun i => if i=0 then 1 else 0),fun i => ?_,?_⟩⟩
    · by_cases h : i=0 <;> simp [h]
    · simp
  exact ⟨Classical.choice (pure n),Classical.choice (pure m)⟩

private theorem borel_sum {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B] : BorelSpace (A⊕B) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro S hS
    obtain ⟨left,right⟩ := measurableSet_sum_iff.mp hS
    have eq : S=Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
      ext x; cases x <;> simp
    rw [eq]
    letI : MeasurableSpace (A⊕B) := borel _
    letI : BorelSpace (A⊕B) := ⟨rfl⟩
    exact (IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image.mpr left).union
      (IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image.mpr right)
  · exact MeasurableSpace.generateFrom_le fun S h => measurableSet_sum_iff.mpr
      ⟨(h.preimage continuous_inl).measurableSet,(h.preimage continuous_inr).measurableSet⟩

attribute [local instance] borel_sum

instance gamePlanBorel {n m : ℕ} : BorelSpace (Plan (Cell n m) ℤ (SimplexReport n m)) :=
  Pi.borelSpace

structure BinnedGame (n m : ℕ) where
  board : Fin n→Fin m→ℝ
  bins : Cell n m→Finset ℤ
  prob : Cell n m→ℤ→ℝ≥0
  total : ∀ q,(∑ y∈bins q,prob q y)=1
  outside : ∀ q y,y∉bins q → prob q y=0

def BinnedGame.experiment {n m : ℕ} (G : BinnedGame n m) (ε : ℝ) :
    Lattice.Environment (Cell n m) ℤ (SimplexReport n m) :=
  ⟨G.bins,G.prob,G.total,G.outside,{x | Good G.board ε x.1.val x.2.val}⟩

theorem compact_report_good {n m : ℕ} (A : Fin n→Fin m→ℝ) (ε : ℝ) :
    IsClosed {x : SimplexReport n m | Good A ε x.1.val x.2.val} := by
  let row (i : Fin n) := {x : SimplexReport n m | rowPay A x.2.val i - baseline A x.1.val x.2.val ≤ ε}
  let col (j : Fin m) := {x : SimplexReport n m | baseline A x.1.val x.2.val - colPay A x.1.val j ≤ ε}
  have eq : {x : SimplexReport n m | Good A ε x.1.val x.2.val}=(⋂ i,row i)∩(⋂ j,col j) := by
    ext x
    simp only [row,col,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Good]
    exact ⟨fun h => h.2.2, fun h => ⟨x.1.property,x.2.property,h⟩⟩
  rw [eq]
  have pp (i : Fin n) : Continuous (fun x : SimplexReport n m => x.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have qq (j : Fin m) : Continuous (fun x : SimplexReport n m => x.2.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have r (i : Fin n) : Continuous (fun x : SimplexReport n m => rowPay A x.2.val i) :=
    continuous_finset_sum _ fun j _ => continuous_const.mul (qq j)
  have c (j : Fin m) : Continuous (fun x : SimplexReport n m => colPay A x.1.val j) :=
    continuous_finset_sum _ fun i _ => (pp i).mul continuous_const
  have b : Continuous (fun x : SimplexReport n m => baseline A x.1.val x.2.val) :=
    continuous_finset_sum _ fun i _ => (pp i).mul (r i)
  exact (isClosed_iInter fun i => isClosed_le ((r i).sub b) continuous_const).inter
    (isClosed_iInter fun j => isClosed_le (b.sub (c j)) continuous_const)

variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]

/-- The truncated lattice experiment may use arbitrary integer bin labels,
environment-dependent finite supports and any list of noise assignments. Its
normalizing cost for a board is the actual optimum over globally correct
rules and every admissible noise law in the original observation model. -/
theorem matrix_game_lattice_value {Θ : Type} (G : Θ→BinnedGame n m) (k : ℕ)
    {ε δ β : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ) (hd' : δ<1) (hb : 0<β) :
    let E := fun i => (G i).experiment ε
    let t := fun i => (pointwise (G i).board c ε δ).toReal
    Lattice.optimalLevel E t k β = ⨆ w : Lattice.Prices E,ENNReal.ofReal (Lattice.priceValue E t k β w) := by
  apply Lattice.competitive_lattice_value
  · exact fun i => compact_report_good (G i).board ε
  · intro i
    have nn : 2≤n := Fin.nontrivial_iff_two_le.mp inferInstance
    have a : 0<(1:ℝ≥0∞)-ENNReal.ofReal δ := tsub_pos_iff_lt.mpr (by
      rw [←ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hd')
    have np : 0<(↑(n/2:ℕ):ℝ≥0∞) := by exact_mod_cast (show 0<n/2 by omega)
    have cap := pointwise_ge_paired_action_coverage (G i).board c ε δ
    exact ENNReal.toReal_pos (ne_of_gt ((ENNReal.mul_pos_iff.mpr ⟨np.trans_le (le_max_left ..),a⟩).trans_le cap))
      (pointwise_ne_top_of_confidence _ hc he hd hd'.le)
  · exact hb

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
