import MatrixGames.EquilibriumCertificates.PointwiseCostAlgorithm
import MatrixGames.EquilibriumCertificates.CauchyTargetSandwich

/-! # Computing a query-cost interval from a Cauchy-oracle board

The algorithm reads one rational approximation to the target, then calls
the same finite ordered-ring bisection as for rational targets.
-/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open AdaptiveExperiment AdaptiveExperiment.FiniteChannel AdaptiveExperiment.OracleBudget BlockContrast
open scoped ENNReal
variable {n m : ℕ}

def cauchyBracket (solve : Sentence→Bool) (read : ℕ→Fin n→Fin m→ℚ) (η ε δ ρ : ℚ) : ℚ×ℚ :=
  let e := min 1 ρ/10
  let g := compute n m η ε δ e
  let A := read (centerLevel g n m e)
  let J := g.windowBins+1
  let W := Finset.Icc (-(J:ℤ)) (J:ℤ)
  let out := priceBracket solve η g.ξ W (fun a => A a.1 a.2) g.h g.r g.reports g.horizon
    (sweepLength n m g.backup) A ε (δ+3*g.γ) e
  (max 0 (out.1-4*e),out.2+3*e)

theorem cauchy_bracket_correct [NeZero n] [NeZero m] (solve : Sentence→Bool)
    (sound : ∀ S,solve S=true ↔ S.TrueInReal) {A : Fin n→Fin m→ℝ} (b : CauchyBoard A)
    {η ε δ ρ : ℚ} (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (ap : 0<ρ) :
    let out := cauchyBracket solve b.read η ε δ ρ
    let T := pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
    (out.1:ℝ)≤T.toReal ∧ T.toReal≤(out.2:ℝ) ∧ out.2-out.1≤ρ ∧ T≠⊤ := by
  let e := min 1 ρ/10
  have ea : 0<e := div_pos (lt_min (by norm_num) ap) (by norm_num)
  let g := compute n m η ε δ e
  have cc := compute_certified n m yp ep dp ea
  have gp : 0<g.γ := cc.γpos
  let R := rationalCenter b g e
  let W := window (g.windowBins+1)
  let U := sweepLength n m g.backup
  let out := priceBracket solve η g.ξ W (fun a => R a.1 a.2) g.h g.r g.reports g.horizon U R ε (δ+3*g.γ) e
  let V := cauchyValue b yp ep dp ea
  let T := pointwise A (sqNN (η:ℝ)) (ε:ℝ) (δ:ℝ)
  have cert := physical_price_bracket solve sound yp cc.ξpos W (fun a => R a.1 a.2)
    cc.hpos cc.rpos g.reports g.horizon U R ε (δ+3*g.γ) e (by positivity) ea
  rw [show ((δ+3*g.γ:ℚ):ℝ)=(δ:ℝ)+3*(g.γ:ℝ) by norm_cast] at cert
  change (out.1:ℝ)≤V.toReal ∧ V.toReal≤(out.2:ℝ) ∧ out.2-out.1≤e ∧ V≠⊤ at cert
  obtain ⟨forward,reverse⟩ := cauchy_oracle_sandwich b yp ep dp ea
  have ft : T≠⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨cert.2.2.2,ENNReal.ofReal_ne_top⟩) reverse
  have ea' : 0<(e:ℝ) := Rat.cast_pos.mpr ea
  have t1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ft,ENNReal.ofReal_ne_top⟩) forward
  have t2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨cert.2.2.2,ENNReal.ofReal_ne_top⟩) reverse
  change V.toReal≤(T+ENNReal.ofReal (4*(e:ℝ))).toReal at t1
  change T.toReal≤(V+ENNReal.ofReal (3*(e:ℝ))).toReal at t2
  rw [ENNReal.toReal_add ft ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at t1
  rw [ENNReal.toReal_add cert.2.2.2 ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at t2
  change ((max 0 (out.1-4*e):ℚ):ℝ) ≤ T.toReal ∧ T.toReal≤((out.2+3*e:ℚ):ℝ) ∧ out.2+3*e-max 0 (out.1-4*e)≤ρ ∧ _
  push_cast
  have width : 8*e≤ρ := by dsimp [e]; linarith [min_le_right (1:ℚ) ρ,min_le_right (1:ℚ) ρ]
  exact ⟨max_le ENNReal.toReal_nonneg (by linarith [cert.1]),by linarith [cert.2.1],
    by linarith [le_max_right 0 (out.1-4*e),cert.2.2.1],ft⟩

end GameUniqueness.EquilibriumCertificates.OrderedRing
