import MatrixGames.EquilibriumCertificates.FallbackPolicyEncoding

/-! The product Borel structure of measurable contingent plans with simplex reports. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
open MeasureTheory Set Topology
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

instance paid_game_borel {n m : ℕ} {Y : Type*} [Countable Y] :
    BorelSpace (Tables n m Y (SimplexReport n m)) := by
  letI : SecondCountableTopology (SimplexReport n m) := by unfold SimplexReport; infer_instance
  letI : SecondCountableTopology Unit := Finite.toSecondCountableTopology
  letI : BorelSpace Unit := inferInstance
  letI : SecondCountableTopology (Unit⊕SimplexReport n m) := inferInstance
  letI : SecondCountableTopology (Cell n m) := inferInstance
  letI : SecondCountableTopology ((Unit⊕SimplexReport n m)⊕Cell n m) := inferInstance
  exact Pi.borelSpace

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
