import MatrixGames.EquilibriumCertificates.RationalProxyDecision
import MatrixGames.EquilibriumCertificates.FiniteConditionalMeans
import MatrixGames.EquilibriumCertificates.SubgaussianTransportBounds

/-! # A decision on actual rational observation laws

A finite table of rational weights and atoms defines a Borel measure on
the real line. A successful screen certifies its moment-generating
function at every real tilt. Conversely the screen accepts every centered
table of the requested inner scale. Both statements use the distribution
itself as the observation law.
-/

namespace GameUniqueness.EquilibriumCertificates.RationalNoiseScreen
open MeasureTheory ProbabilityTheory Finset Real FiniteNoiseScale
open scoped BigOperators NNReal ENNReal
variable {I : Type*} [Fintype I]
noncomputable section

def law (p x : I→ℚ) : Measure ℝ :=
  ConditionalAtoms.mix (fun i => Real.toNNReal (p i:ℝ)) (fun i => Measure.dirac (x i:ℝ))

theorem law_integral (p x : I→ℚ) (nn : ∀ i,0≤p i) (f : ℝ→ℝ) :
    (∫ v,f v ∂law p x)=∑ i,(p i:ℝ)*f (x i) := by
  rw [law,ConditionalAtoms.mix_integral _ _ (fun _ => integrable_dirac)]
  apply sum_congr rfl
  intro i _
  simp only [integral_dirac,Real.coe_toNNReal _ (show 0≤(p i:ℝ) by exact_mod_cast nn i)]

theorem law_probability {p x : I→ℚ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1) :
    IsProbabilityMeasure (law p x) := by
  apply ConditionalAtoms.mix_probability
  apply NNReal.eq
  push_cast
  have eq (i : I) : (Real.toNNReal (p i:ℝ):ℝ)=(p i:ℝ) := Real.coe_toNNReal _ (by exact_mod_cast nn i)
  simp only [eq]
  exact_mod_cast full

theorem law_proxy_iff (p x : I→ℚ) (nn : ∀ i,0≤p i) (c : ℝ≥0) :
    HasSubgaussianMGF id c (law p x) ↔
      ∀ t : ℝ, moment (fun i => (p i:ℝ)) (fun i => (x i:ℝ)) t ≤ exp ((c:ℝ)*t^2/2) := by
  constructor
  · intro h t
    have b := h.mgf_le t
    change (∫ v,exp (t*v) ∂law p x)≤_ at b
    rwa [law_integral p x nn] at b
  · intro h
    refine ⟨fun t => ConditionalAtoms.mix_integrable _ _ (fun _ => integrable_dirac),fun t => ?_⟩
    change (∫ v,exp (t*v) ∂law p x)≤_
    rw [law_integral p x nn]
    exact h t

theorem variance_of_proxy {p x : I→ℚ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1)
    {s : ℚ} (sp : 0≤s) (sg : HasSubgaussianMGF id ⟨(s:ℝ),by exact_mod_cast sp⟩ (law p x)) :
    variance p x≤s := by
  letI := law_probability (x:=x) nn full
  have b := MatrixGames.EquilibriumCertificates.NoiseApproximation.proxy_second_moment sg
  rw [law_integral p x nn] at b
  change (∑ i,(p i:ℝ)*(x i:ℝ)^2) ≤ (s:ℝ) at b
  unfold variance
  exact_mod_cast b

theorem law_screen {p x : I→ℚ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1)
    (mean : ∑ i,p i*x i=0) {M s g : ℚ} (Mb : 0≤M) (sp : 0≤s) (gp : 0<g)
    (bounded : ∀ i,|x i|≤M) :
    (HasSubgaussianMGF id ⟨(s:ℝ),by exact_mod_cast sp⟩ (law p x) → accepts p x M s g=true) ∧
    (accepts p x M s g=true → HasSubgaussianMGF id
      ⟨((s+2*g:ℚ):ℝ),by exact_mod_cast (show 0≤s+2*g by positivity)⟩ (law p x)) := by
  constructor
  · intro sg
    have h := (law_proxy_iff p x nn ⟨(s:ℝ),by exact_mod_cast sp⟩).mp sg
    apply accepts_inner_proxy (M:=M) nn full sp gp (variance_of_proxy (p:=p) (x:=x) nn full sp sg)
    exact h
  · intro pass
    apply (law_proxy_iff p x nn _).mpr
    exact accepted_proxy (p:=p) (x:=x) nn full mean Mb sp gp bounded pass

end
end GameUniqueness.EquilibriumCertificates.RationalNoiseScreen
