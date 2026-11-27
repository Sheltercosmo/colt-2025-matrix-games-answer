import MatrixGames.EquilibriumCertificates.RandomizedRuleMixtures
import MatrixGames.EquilibriumCertificates.PointwiseLearningBounds
import Mathlib.Analysis.Convex.Continuous

/-! # The operational cost as a function of error probability

Randomizing between globally valid rules gives convexity in the allowed error
probability on the whole open unit interval. This also gives local Lipschitz
continuity at each interior confidence level. -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section
variable {n m : ℕ}

theorem pointwise_interpolate (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε : ℝ) {α β r : ℝ}
    (ha : 0≤α) (hb : 0≤β) (hr : 0<r) (hr' : r<1) :
    pointwise A c ε (r*α+(1-r)*β) ≤ ENNReal.ofReal r * pointwise A c ε α +
      ENNReal.ofReal (1-r) * pointwise A c ε β := by
  unfold pointwise
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr')).ne' ENNReal.ofReal_ne_top,
    ENNReal.iInf_add]
  apply le_iInf
  intro P
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro Q
  refine (iInf_le _ ⟨mixRule r P.1 Q.1,mixed_global P.2 Q.2 ha hb hr hr'⟩).trans (iSup_le fun E => ?_)
  rw [mixed_expected _ _ hr hr']
  exact add_le_add (mul_le_mul_left' (le_iSup (fun F : CellLaws A c => expected P.1 F) E) _)
    (mul_le_mul_left' (le_iSup (fun F : CellLaws A c => expected Q.1 F) E) _)

theorem pointwise_ne_top_of_confidence [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ)
    {c : ℝ≥0} (hc : 0<c) {ε δ : ℝ} (he : 0<ε) (hd : 0<δ) (hd' : δ≤1) :
    pointwise A c ε δ ≠ ⊤ := by
  have ub := NamedFamily.pointwise_named_upper (selectedStrict A he) he hc hd hd'
  exact ne_top_of_le_ne_top (by unfold precision; finiteness) ub

theorem pointwise_confidence_convex [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ)
    {c : ℝ≥0} (hc : 0<c) {ε : ℝ} (he : 0<ε) :
    ConvexOn ℝ (Ioo 0 1) (fun δ => (pointwise A c ε δ).toReal) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy u v hu hv one
  simp only [smul_eq_mul]
  rcases hu.eq_or_lt with eq|hu'
  · subst u; simp at one; subst v; simp
  rcases hv.eq_or_lt with eq|hv'
  · subst v; simp at one; subst u; simp
  have ev : v = 1-u := by linarith
  have ub := pointwise_interpolate A c ε hx.1.le hy.1.le hu' (by linarith : u<1)
  rw [←ev] at ub
  have nx := pointwise_ne_top_of_confidence A hc he hx.1 hx.2.le
  have ny := pointwise_ne_top_of_confidence A hc he hy.1 hy.2.le
  have fx := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=u)) nx
  have fy := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=v)) ny
  simpa only [ENNReal.toReal_add fx fy,ENNReal.toReal_mul,ENNReal.toReal_ofReal hu,ENNReal.toReal_ofReal hv] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fx,fy⟩) ub

theorem pointwise_confidence_locallyLipschitz [NeZero n] [NeZero m] (A : Fin n → Fin m → ℝ)
    {c : ℝ≥0} (hc : 0<c) {ε : ℝ} (he : 0<ε) :
    LocallyLipschitzOn (Ioo 0 1) (fun δ => (pointwise A c ε δ).toReal) :=
  (pointwise_confidence_convex A hc he).locallyLipschitzOn isOpen_Ioo

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
