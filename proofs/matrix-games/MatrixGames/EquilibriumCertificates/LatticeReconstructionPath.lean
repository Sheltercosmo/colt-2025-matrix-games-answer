import MatrixGames.EquilibriumCertificates.LatticeProgramExecution
import MatrixGames.EquilibriumCertificates.BoundedPrefixDecision

/-! # Agreement of a reconstructed integer-history plan with an original adaptive rule -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Function
open scoped NNReal ENNReal
noncomputable section
variable {n m H : ℕ} [NeZero n] [NeZero m]

omit [NeZero n] [NeZero m] in
private theorem price_elapsed (P : Rule n m) (w : Tape n m) (s : ℕ)
    (before : ∀ j : Fin s,¬stops P j w) : (s:ℝ≥0∞)≤count P w := by
  unfold count; refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range s))
  calc _ = ∑ _j ∈ Finset.range s,(1:ℝ≥0∞) := by simp
       _ ≤ _ := Finset.sum_le_sum fun j hj => by
         have no : ∀ i : Fin (j+1),¬stops P i w := fun i => before ⟨i.val,by have := Finset.mem_range.mp hj; omega⟩
         rw [if_pos no]

omit [NeZero n] [NeZero m] in
private theorem decoded_snoc {Ω : Type*} [MeasurableSpace Ω] (D : Reconstruction n m ℤ Ω)
    (z : Ω) (h : GameHistory n m) (a : Cell n m) (y : ℤ) :
    decodePast D z (publicPath (h++[(a,y)])) =
      appendObservation h.length (decodePast D z (publicPath h)) (D.read h.length (z,a,y)) := by
  rw [←publicPath_snoc]
  unfold decodePast appendObservation; congr 1
  funext j; by_cases eq : j=h.length
  · subst j; simp
  · simp [update_of_ne eq]

/-- Coupling a plan to a real tape preserves every queried cell up to the
horizon. Its simplex-valued direct answer is the repaired original first stop. -/
theorem reconstructed_play {Ω : Type*} [MeasurableSpace Ω] (P : Rule n m) (D : Reconstruction n m ℤ Ω)
    (z : Ω) (w : Tape n m) (b : Input n m ℤ) (k : ℕ) (h : GameHistory n m)
    (past : decodePast D z (publicPath h)=atStage P w h.length)
    (older : ∀ j : Fin h.length,¬stops P j w)
    (read : ∀ t q, t<h.length+k → ∃ y,b t q=some y ∧ D.read t (z,q,y)=w (some (t,q))) :
    let out := play (reconstructedPlan P D z) b k h
    (out.1:ℝ≥0∞)≤count P w ∧
      ∀ x,out.2=some x → firstStop P out.1 w ∧ x=asAnswer (repair (P.advice out.1 (atStage P w out.1))) := by
  induction k generalizing h with
  | zero => exact ⟨price_elapsed P w h.length older,fun _ bad => by contradiction⟩
  | succ k ih =>
    dsimp only
    rw [play,reconstructedPlan,past]
    by_cases stop : stops P h.length w
    · change P.halt h.length (atStage P w h.length)=true at stop
      simp only [if_pos stop]
      exact ⟨price_elapsed P w h.length older,fun x eq => ⟨⟨stop,older⟩,(Option.some.inj eq).symm⟩⟩
    · have no : ¬P.halt h.length (atStage P w h.length)=true := stop
      simp only [if_neg no]
      let a := P.cell h.length (atStage P w h.length)
      obtain ⟨y,bin,real⟩ := read h.length a (by omega)
      change b h.length (P.cell h.length (atStage P w h.length))=some y at bin
      rw [bin]
      apply ih (h++[(a,y)])
      · rw [decoded_snoc,past,real]
        simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
        rfl
      · intro j
        rcases lt_or_ge j.val h.length with lt|ge
        · exact older ⟨j.val,lt⟩
        · have eq : j.val=h.length := by have := j.isLt; simp at this; omega
          exact eq ▸ stop
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using read

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
