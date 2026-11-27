import MatrixGames.EquilibriumCertificates.PhysicalPriceBisection
import MatrixGames.EquilibriumCertificates.FiniteOracleSandwich

/-! The original unknown-law benchmark from closed ordered-ring decisions. -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open AdaptiveExperiment AdaptiveExperiment.FiniteChannel AdaptiveExperiment.OracleBudget BlockContrast
open scoped ENNReal
variable {n m : ℕ}

/-- A finite program using rational operations and decisions on closed ordered-ring sentences. -/
def pointwiseBracket (solve : Sentence→Bool) (A : Fin n→Fin m→ℚ) (η ε δ ρ : ℚ) : ℚ×ℚ :=
  let e := min 1 ρ/10
  let g := compute n m η ε δ e
  let W := Finset.Icc (-(g.windowBins:ℤ)) (g.windowBins:ℤ)
  let out := priceBracket solve η g.ξ W (fun a => A a.1 a.2) g.h g.r g.reports g.horizon
    (sweepLength n m g.backup) A ε (δ+3*g.γ) e
  (max 0 (out.1-3*e),out.2+2*e)

/-- With a sound decision procedure, the rational output encloses the exact
pointwise infimum over all globally correct learners on the original oracle.
No minimizer or optimizer witness is required. -/
theorem pointwise_bracket_correct [NeZero n] [NeZero m] (solve : Sentence→Bool)
    (sound : ∀ S,solve S=true ↔ S.TrueInReal) (A : Fin n→Fin m→ℚ)
    {η ε δ ρ : ℚ} (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (ap : 0<ρ) :
    let out := pointwiseBracket solve A η ε δ ρ
    let T := pointwise (fun i j => (A i j:ℝ)) (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
    (out.1:ℝ)≤T.toReal ∧ T.toReal≤(out.2:ℝ) ∧ out.2-out.1≤ρ ∧ T≠⊤ := by
  let e := min 1 ρ/10
  have ea : 0<e := div_pos (lt_min (by norm_num) ap) (by norm_num)
  let g := compute n m η ε δ e
  have b := compute_certified n m yp ep dp ea
  have gp : 0<g.γ := b.γpos
  let X (i : Fin n) (j : Fin m) := (A i j:ℝ)
  let W := window g.windowBins
  let U := sweepLength n m g.backup
  let out := priceBracket solve η g.ξ W (fun a => A a.1 a.2) g.h g.r g.reports g.horizon U A ε (δ+3*g.γ) e
  let V := plannedValue X yp ep dp ea
  let T := pointwise X (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
  have cert := physical_price_bracket solve sound yp b.ξpos W (fun a => A a.1 a.2)
    b.hpos b.rpos g.reports g.horizon U A ε (δ+3*g.γ) e (by positivity) ea
  have ac : ((δ+3*g.γ:ℚ):ℝ)=(δ:ℝ)+3*(g.γ:ℝ) := by norm_cast
  rw [ac] at cert
  change (out.1:ℝ)≤V.toReal ∧ V.toReal≤(out.2:ℝ) ∧ out.2-out.1≤e ∧ V≠⊤ at cert
  obtain ⟨forward,reverse⟩ := finite_oracle_sandwich X yp ep dp ea
  have done := pointwise_interval ea.le cert.2.2.2 ⟨cert.1,cert.2.1⟩ cert.2.2.1 forward reverse
  have width : 6*e ≤ ρ := by dsimp [e]; linarith [min_le_right (1:ℚ) ρ]
  exact ⟨done.1,done.2.1,done.2.2.1.trans width,done.2.2.2⟩

end GameUniqueness.EquilibriumCertificates.OrderedRing
