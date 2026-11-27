import MatrixGames.EquilibriumCertificates.CompetitivePriorLimit
import MatrixGames.EquilibriumCertificates.CompetitiveScaleLower

/-! # Finite-prior limits at arbitrary positive real noise scales -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open Filter Topology BlockContrast
open scoped NNReal ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
  {c : ℝ≥0} {ε δ : ℝ}

/-- The noise proxy may be any positive real. Evaluating the finite-prior
recursions at unit proxy with tolerance ε/√c recovers the competitive ratio
for all original boards and all noise laws of proxy c. -/
theorem physical_competitive_prior_limit (hc : 0<c) (he : 0<ε) (hd : 0<δ) (h1 : δ<1)
    (γ : ℕ→ℝ) (gp : ∀ j,0<γ j) (shrink : Tendsto γ atTop (𝓝 0)) :
    ∃ p : ℕ→LatticeParameters,
      Tendsto (fun j => (p j).priorValue (n:=n) (m:=m) (η:=1) (by norm_num)
        (ε/Real.sqrt c) δ (γ j)) atTop (𝓝 (competitive n m c ε δ)) := by
  have sp : 0<Real.sqrt (c:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hc)
  obtain ⟨p,limit⟩ := competitive_prior_limit (n:=n) (m:=m) (η:=1) (by norm_num) (div_pos he sp) hd h1 γ gp shrink
  have eq := competitive_scale n m 1 (ε/Real.sqrt c) δ sp
  have noise : sqNN (Real.sqrt c)*1=c := by ext; simp [sqNN,Real.sq_sqrt c.coe_nonneg]
  have scaled : Real.sqrt c*(ε/Real.sqrt c)=ε := by field_simp
  have one : sqNN ((1:ℚ):ℝ)=1 := by ext; simp [sqNN]
  rw [noise,scaled] at eq
  exact ⟨p,by simpa only [one,←eq] using limit⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
