import MatrixGames.EquilibriumCertificates.RationalNoiseLaw
import MatrixGames.EquilibriumCertificates.CalibratedNoiseRounding

/-! # Rational coordinates for a finite list of real atom locations

Round each location to the lattice, center using the rational column
weights, and apply a rational contraction. This restores the original
proxy before the finite screening step.
-/

namespace GameUniqueness.EquilibriumCertificates.RationalNoiseAtoms
open MeasureTheory ProbabilityTheory Finset Real ConditionalAtoms NoiseGrid BlockContrast
open scoped BigOperators NNReal ENNReal
variable {I : Type*} [Fintype I]

def raw (h : ℚ) (z : I→ℤ) (i : I) : ℚ := h*(z i:ℚ)
def centered (p : I→ℚ) (h : ℚ) (z : I→ℤ) (i : I) : ℚ :=
  raw h z i - ∑ j,p j*raw h z j
def calibrated (p : I→ℚ) (η h : ℚ) (z : I→ℤ) (i : I) : ℚ :=
  η/(η+h)*centered p h z i

theorem calibrated_center {p : I→ℚ} (full : ∑ i,p i=1) (η h : ℚ) (z : I→ℤ) :
    ∑ i,p i*calibrated p η h z i=0 := by
  simp only [calibrated,centered,mul_sub,←mul_assoc,mul_comm (p _) (η/(η+h)),
    mul_assoc,sum_sub_distrib,←mul_sum,←sum_mul,full,one_mul,sub_self]
  rw [mul_sum,sub_eq_zero]
  exact sum_congr rfl fun _ _ => by ring

noncomputable section
variable [MeasurableSpace I] [DiscreteMeasurableSpace I]

def draw (p : I→ℚ) : Measure I :=
  mix (fun i => Real.toNNReal (p i:ℝ)) (fun i => Measure.dirac i)

theorem draw_integral {p : I→ℚ} (nn : ∀ i,0≤p i) (f : I→ℝ) :
    (∫ i,f i ∂draw p)=∑ i,(p i:ℝ)*f i := by
  rw [draw,mix_integral _ _ (fun _ => integrable_dirac)]
  apply sum_congr rfl
  intro i _
  simp only [integral_dirac,Real.coe_toNNReal _ (show 0≤(p i:ℝ) by exact_mod_cast nn i)]

omit [DiscreteMeasurableSpace I] in
theorem draw_probability {p : I→ℚ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1) :
    IsProbabilityMeasure (draw p) := by
  apply mix_probability
  apply NNReal.eq
  push_cast
  have eq (i : I) : (Real.toNNReal (p i:ℝ):ℝ)=(p i:ℝ) := Real.coe_toNNReal _ (by exact_mod_cast nn i)
  simp only [eq]
  exact_mod_cast full

theorem location_rounding {p : I→ℚ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1)
    (a : I→ℝ) (mean : ∑ i,(p i:ℝ)*a i=0) {η h : ℚ} (ep : 0<η) (hp : 0<h)
    (sg : ∀ t : ℝ,(∑ i,(p i:ℝ)*exp (t*a i))≤exp ((η:ℝ)^2*t^2/2)) :
    let z := fun i => ⌊a i/(h:ℝ)⌋
    (∀ i,|(centered p h z i:ℝ)-a i|≤(h:ℝ)) ∧
      HasSubgaussianMGF id (sqNN (η:ℝ)) (RationalNoiseScreen.law p (calibrated p η h z)) := by
  let z := fun i => ⌊a i/(h:ℝ)⌋
  letI := draw_probability nn full
  have ma : Measurable a := measurable_of_countable a
  have ha : Integrable a (draw p) := mix_integrable _ _ (fun _ => integrable_dirac)
  have m0 : ∫ i,a i ∂draw p=0 := by rw [draw_integral nn,mean]
  have orig : HasSubgaussianMGF a (sqNN (η:ℝ)) (draw p) := by
    refine ⟨fun _ => mix_integrable _ _ (fun _ => integrable_dirac),fun t => ?_⟩
    change (∫ i,exp (t*a i) ∂draw p)≤_
    rw [draw_integral nn]; exact sg t
  obtain ⟨cal,close⟩ := roundDown_centered ma ha m0 (by exact_mod_cast ep : 0<(η:ℝ))
    (by exact_mod_cast hp : 0<(h:ℝ)) orig
  have same (i : I) : (centered p h z i:ℝ) =
      roundDown (h:ℝ) (a i)-∫ j,roundDown (h:ℝ) (a j) ∂draw p := by
    rw [draw_integral nn]
    simp [centered,raw,z,roundDown]
  constructor
  · intro i; change |(centered p h z i:ℝ)-a i|≤_; rw [same i]; exact close i
  · apply (RationalNoiseScreen.law_proxy_iff p _ nn _).mpr
    intro t
    have b := cal.mgf_le t
    change (∫ i,exp (t*((η:ℝ)/((η:ℝ)+h)*(roundDown (h:ℝ) (a i)-∫ j,roundDown (h:ℝ) (a j) ∂draw p))) ∂draw p)≤_ at b
    rw [draw_integral nn] at b
    unfold FiniteNoiseScale.moment
    apply le_trans _ b
    apply sum_le_sum
    intro i _
    change (p i:ℝ)*exp (t*(calibrated p η h z i:ℝ))≤_
    simp only [calibrated,Rat.cast_mul,Rat.cast_div,Rat.cast_add,same,le_refl]

end
end GameUniqueness.EquilibriumCertificates.RationalNoiseAtoms
