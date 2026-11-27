import MatrixGames.EquilibriumCertificates.RationalNoiseLaw
import MatrixGames.EquilibriumCertificates.UniformBinReconstruction

/-! # Exact bin probabilities for an atomic observation with uniform noise

Each contribution is the overlap of two intervals, divided by the uniform
window length. The formula is piecewise affine in the unknown cell mean
and in the endpoints when the jitter radius is fixed.
-/
namespace GameUniqueness.EquilibriumCertificates.ObservationBins
open MeasureTheory Set UniformSmoothing RationalNoiseScreen
open scoped Interval ENNReal NNReal BigOperators
noncomputable section

def fraction (l u z r : ℝ) := max (min u (z+r)-max l (z-r)) 0/(2*r)

private theorem mean_interval {r : ℝ} (rp : 0<r) (l u z : ℝ) :
    UniformSmoothing.average r ((Ico l u).indicator (fun _ => (1:ℝ))) z=fraction l u z r := by
  rw [UniformSmoothing.average,intervalIntegral.integral_of_le (show z-r≤z+r by linarith)]
  have eq : (Ioc (z-r) (z+r):Set ℝ)=ᵐ[volume]Ico (z-r) (z+r) :=
    (Ico_ae_eq_Ioc' (by simp) (by simp)).symm
  rw [setIntegral_congr_set eq,integral_indicator_const (1:ℝ) measurableSet_Ico,measureReal_restrict_apply measurableSet_Ico]
  rw [Ico_inter_Ico,Real.volume_real_Ico,smul_eq_mul,mul_one]
  rfl

theorem atomic_bin_probability {I : Type*} [Fintype I] (p x : I→ℚ) (nn : ∀ i,0≤p i)
    (full : ∑ i,p i=1) (m l u : ℝ) {r : ℝ} (rp : 0<r) :
    (smoothedLaw (law p x) (fun v => m+v) r).real (Ico l u) =
      ∑ i,(p i:ℝ)*fraction l u (m+(x i:ℝ)) r := by
  letI := law_probability (x:=x) nn full
  let f := (Ico l u).indicator (fun _ => (1:ℝ))
  have mf : Measurable f := measurable_const.indicator measurableSet_Ico
  have bf (z : ℝ) : f z∈Icc 0 1 := by by_cases hz : z∈Ico l u <;> simp [f,hz]
  rw [←integral_indicator_one measurableSet_Ico]
  change (∫ z,f z ∂smoothedLaw (law p x) (fun v => m+v) r)=_
  rw [smoothed_integral (μ:=law p x) (X:=fun v : ℝ => m+v) (show Measurable (fun v : ℝ => m+v) by fun_prop) rp mf bf,law_integral p x nn]
  simp only [f,mean_interval rp]

theorem bin_fiber (o : ℝ) {h : ℝ} (hp : 0<h) (j : ℤ) :
    index o h ⁻¹' {j} = Ico (edge o h j) (edge o h (j+1)) := by
  ext x
  change ⌊(x-o)/h⌋=j ↔ _
  rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
  simp only [mem_Ico,edge,Int.cast_add,Int.cast_one]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem atomic_symbol_probability {I : Type*} [Fintype I] (p x : I→ℚ) (nn : ∀ i,0≤p i)
    (full : ∑ i,p i=1) (m o : ℝ) {h r : ℝ} (hp : 0<h) (rp : 0<r) (j : ℤ) :
    ((smoothedLaw (law p x) (fun v => m+v) r).map (index o h)).real {j} =
      ∑ i,(p i:ℝ)*fraction (edge o h j) (edge o h (j+1)) (m+(x i:ℝ)) r := by
  rw [measureReal_def,Measure.map_apply (index_measurable o h) (measurableSet_singleton j),bin_fiber o hp j]
  exact atomic_bin_probability p x nn full m _ _ rp

end
end GameUniqueness.EquilibriumCertificates.ObservationBins
