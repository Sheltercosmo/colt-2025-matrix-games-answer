import MatrixGames.EquilibriumCertificates.FallbackPolicyPaths
import MatrixGames.EquilibriumCertificates.IndependentFeedbackRows
import MatrixGames.EquilibriumCertificates.PaidOraclePlans

/-! The exact expected performance of a contingent plan on an independent physical bin table. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
open FiniteExperiment PaidOracle MeasureTheory Finset
open scoped BigOperators ENNReal
noncomputable section
variable {n m : ℕ} {Y O : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

def feedbackPrice (E : PaidOracle.Environment (Cell n m) Y O) (U : ℝ) (err : Bool) (r : ℕ×Option O) :=
  (if err then 0 else (r.1:ℝ)) + stopValue U err E.good (r.2.elim (.inl ()) Sum.inr)

theorem record_expectation (E : PaidOracle.Environment (Cell n m) Y O) (U : ℝ) (err : Bool)
    (ν : Cell n m→Measure (Option Y)) [∀ q,IsProbabilityMeasure (ν q)]
    (mass : ∀ q y, (ν q).real {y}=(E.obs q).mass y) (p : Tables n m Y O)
    (k : ℕ) (h : History n m Y) :
    (∫ b,feedbackPrice E U err (sampleRecord p k h b) ∂blockLaw ν k)=deterministicCharge E U err p k h := by
  classical
  induction k generalizing h with
  | zero =>
    rcases eq : p h with ((u|x)|q) <;> cases err <;>
      simp [sampleRecord,feedbackPrice,deterministicCharge,finalChoice,eq,accepted]
  | succ k ih =>
    rw [deterministicCharge]
    rcases eq : p h with ((u|x)|q)
    · cases err <;> simp [sampleRecord,feedbackPrice,eq,accepted]
    · cases err <;> simp [sampleRecord,feedbackPrice,eq,accepted]
    · let f (w : Option Y×Blocks n m Y k) := match w.1 with
        | none => stopValue U err E.good (.inl ())
        | some y => feedbackPrice E U err (sampleRecord p k (h++[(q,y)]) w.2)
      have path (b : Blocks n m Y (k+1)) :
          feedbackPrice E U err (sampleRecord p (k+1) h b) =
            (if err then (0:ℝ) else 1) + f (b 0 q,fun j => b j.succ) := by
        cases e : b 0 q with
        | none => cases err <;> simp [sampleRecord,eq,e,feedbackPrice,f]
        | some y => cases err <;> simp [sampleRecord,eq,e,feedbackPrice,f] <;> ring
      simp_rw [path]
      rw [integral_add (integrable_const _) Integrable.of_finite,integral_const,measureReal_univ_eq_one,one_smul,
        fresh_integral ν k q f,Fintype.sum_option]
      have nil : (∫ b,f (none,b) ∂blockLaw ν k) = stopValue U err E.good (.inl ()) := by simp [f]
      have some (y : Y) : (∫ b,f (Option.some y,b) ∂blockLaw ν k) =
          deterministicCharge E U err p k (h++[(q,y)]) := ih _
      simp only [mass,nil,some,Sum.elim_inr]
      cases err <;> simp [stopValue] <;> ring

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel.PaidFeedback
