import MatrixGames.EquilibriumCertificates.FiniteNoiseOracle
import MatrixGames.EquilibriumCertificates.FiniteFeedbackRisk

/-! # Probability of each retained symbol and of overflow

The finite channel applied to any enumerated oracle has exactly the
piecewise-affine interval probabilities used by the ordered-ring program.
Overflow receives the remaining mass.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set UniformSmoothing ObservationBins NoiseNet NoiseTables
open scoped BigOperators NNReal ENNReal
noncomputable section
variable {n m : ℕ} {A : Fin n→Fin m→ℝ}

theorem net_smoothing {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) (d : Cell n m→NetMember η ξ)
    (a : Cell n m) {r : ℝ} (rp : 0<r) :
    smoothedLaw ((netOracle A ep xp d).marginal a) id r=
      smoothedLaw (atomLaw (d a)) (fun x => A a.1 a.2+x) r := by
  letI : IsProbabilityMeasure (atomLaw (d a)) := ((effective_noise_net ep xp).1 _ (d a).2).1
  letI := (netOracle A ep xp d).probability a
  apply (smoothed_source _ rp).symm
  exact ⟨measurable_const.add measurable_id,rfl⟩

theorem retained_fiber (W : Finset ℤ) (o h : ℝ) (j : W) :
    windowBin W o h ⁻¹' {some j}=index o h ⁻¹' {j.val} := by
  ext x
  by_cases hj : index o h x∈W
  · simp [windowBin,retained,hj,Subtype.ext_iff]
  · have ne : index o h x≠j.val := fun eq => hj (eq ▸ j.property)
    simp [windowBin,retained,hj,ne]

def netFraction {η ξ : ℚ} (d : NetMember η ξ) (m o h r : ℝ) (j : ℤ) :=
  ∑ i,(mass d.1 i:ℝ)*fraction (edge o h j) (edge o h (j+1)) (m+(output d.1 η i:ℝ)) r

theorem retained_probability {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) (d : Cell n m→NetMember η ξ)
    (W : Finset ℤ) (o : Cell n m→ℝ) {h r : ℝ} (hp : 0<h) (rp : 0<r) (a : Cell n m) (j : W) :
    (symbolLaw (gridEncoder W o h r rp) (netOracle A ep xp d) a).real {some j} =
      netFraction (d a) (A a.1 a.2) (o a) h r j := by
  have full := (Finset.mem_filter.mp (d a).property).2.1
  have nn (i) : 0≤mass (d a).1 i := by unfold mass; positivity
  rw [←(gridEncoder_law W o h r rp (netOracle A ep xp d) a).map_eq,
    measureReal_def,Measure.map_apply (windowBin_m ..) (measurableSet_singleton _),retained_fiber,bin_fiber _ hp,net_smoothing ep xp d a rp]
  exact atomic_bin_probability _ _ nn full _ _ _ rp

theorem overflow_probability {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) (d : Cell n m→NetMember η ξ)
    (W : Finset ℤ) (o : Cell n m→ℝ) {h r : ℝ} (hp : 0<h) (rp : 0<r) (a : Cell n m) :
    (symbolLaw (gridEncoder W o h r rp) (netOracle A ep xp d) a).real {none} =
      1-∑ j : W, netFraction (d a) (A a.1 a.2) (o a) h r j := by
  let Q := symbolLaw (gridEncoder W o h r rp) (netOracle A ep xp d) a
  have all : (∑ j : Option W,Q.real {j})=1 := by
    simpa using sum_measureReal_singleton (μ:=Q) (Finset.univ : Finset (Option W))
  rw [Fintype.sum_option] at all
  have eq (j : W) : Q.real {some j}=netFraction (d a) (A a.1 a.2) (o a) h r j :=
    retained_probability ep xp d W o hp rp a j
  simp only [eq] at all
  change Q.real {none}=_
  linarith

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
