import MatrixGames.EquilibriumCertificates.SmoothedAdaptiveObservations
import Mathlib.MeasureTheory.Function.Floor

/-! # Reconstructing a smoothed observation from its bin

Replacing a point by a fresh uniform point in its lattice bin preserves
the integral of every bounded test on every complete bin. Only the two
end pieces of a translated uniform window can contribute to the error.
The conclusion applies to arbitrary input laws, including laws with atoms.
-/

namespace GameUniqueness.EquilibriumCertificates.ObservationBins
open MeasureTheory Set intervalIntegral UniformSmoothing AdaptiveExperiment
open scoped NNReal ENNReal Interval
noncomputable section

def index (o h x : ℝ) : ℤ := ⌊(x-o)/h⌋
def edge (o h : ℝ) (i : ℤ) := o+h*(i:ℝ)
def midpoint (o h x : ℝ) := edge o h (index o h x)+h/2
def binTest (o h : ℝ) (f : ℝ→ℝ) (x : ℝ) := average (h/2) f (midpoint o h x)

theorem index_measurable (o h : ℝ) : Measurable (index o h) := ((measurable_id.sub_const o).div_const h).floor
theorem midpoint_measurable (o h : ℝ) : Measurable (midpoint o h) := by
  apply Measurable.add_const
  exact (measurable_of_countable (edge o h)).comp (index_measurable o h)

private theorem limits (o : ℝ) {h : ℝ} (hp : 0<h) (x : ℝ) :
    edge o h (index o h x) ≤ x ∧ x ≤ edge o h (index o h x)+h := by
  have lo := (le_div_iff₀ hp).mp (Int.floor_le ((x-o)/h))
  have hi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((x-o)/h))
  dsimp [edge,index]; constructor <;> linarith

private theorem edge_succ (o h : ℝ) (i : ℤ) : edge o h (i+1)=edge o h i+h := by
  dsimp [edge]; push_cast; ring

private theorem interior (o : ℝ) {h : ℝ} (hp : 0<h) (i : ℤ) {x : ℝ}
    (mem : x∈Ioo (edge o h i) (edge o h (i+1))) : index o h x=i := by
  apply Int.floor_eq_iff.mpr
  rw [le_div_iff₀ hp,div_lt_iff₀ hp]
  rw [edge_succ] at mem
  rcases mem with ⟨a,b⟩
  dsimp [edge] at a b
  constructor <;> linarith

private theorem valid_test (o : ℝ) {h : ℝ} (hp : 0<h) {f : ℝ→ℝ} (mf : Measurable f)
    (hf : ∀ x,f x∈Icc 0 1) : Measurable (binTest o h f) ∧ ∀ x,binTest o h f x∈Icc 0 1 :=
  ⟨(average_continuous (half_pos hp) mf hf).measurable.comp (midpoint_measurable o h),
   fun x => average_range (half_pos hp) mf hf _⟩

private theorem bin_integral (o : ℝ) {h : ℝ} (hp : 0<h) {f : ℝ→ℝ} (mf : Measurable f)
    (hf : ∀ x,f x∈Icc 0 1) (i : ℤ) :
    (∫ z in edge o h i..edge o h (i+1),binTest o h f z)=∫ z in edge o h i..edge o h (i+1),f z := by
  let a := edge o h i
  let b := edge o h (i+1)
  have step : b=a+h := edge_succ .. 
  have ord : a≤b := by linarith
  have good := valid_test o hp mf hf
  let v := average (h/2) f (a+h/2)
  have local_eq (z) (hz : z∈Ioo a b) : binTest o h f z=v := by
    dsimp only [binTest,midpoint,v]; rw [interior o hp i hz]
  have integ : IntervalIntegrable (binTest o h f) volume a b := locally_integrable good.1 good.2 _ _
  have eq : (∫ z in a..b,binTest o h f z)=∫ _ in a..b,v := le_antisymm
    (integral_mono_on_of_le_Ioo ord integ intervalIntegrable_const (fun z hz => (local_eq z hz).le))
    (integral_mono_on_of_le_Ioo ord intervalIntegrable_const integ (fun z hz => (local_eq z hz).ge))
  change (∫ z in a..b,binTest o h f z)=∫ z in a..b,f z
  rw [eq,intervalIntegral.integral_const,smul_eq_mul]
  dsimp only [v,UniformSmoothing.average]
  rw [show a+h/2-h/2=a by ring,show a+h/2+h/2=b by linarith,show 2*(h/2)=h by ring,show b-a=h by linarith]
  field_simp

private theorem consecutive (o : ℝ) {h : ℝ} (hp : 0<h) {f : ℝ→ℝ} (mf : Measurable f)
    (hf : ∀ x,f x∈Icc 0 1) (i : ℤ) (n : ℕ) :
    (∫ z in edge o h i..edge o h (i+n),binTest o h f z)=∫ z in edge o h i..edge o h (i+n),f z := by
  have good := valid_test o hp mf hf
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [←add_assoc]
    rw [←integral_add_adjacent_intervals (locally_integrable good.1 good.2 (edge o h i) (edge o h (i+n))) (locally_integrable good.1 good.2 _ _),
      ←integral_add_adjacent_intervals (locally_integrable mf hf (edge o h i) (edge o h (i+n))) (locally_integrable mf hf _ _),ih,bin_integral o hp mf hf]

theorem window_error (o : ℝ) {h : ℝ} (hp : 0<h) {f : ℝ→ℝ} (mf : Measurable f)
    (hf : ∀ x,f x∈Icc 0 1) {a b : ℝ} (ord : a≤b) :
    |(∫ z in a..b,binTest o h f z)-∫ z in a..b,f z|≤2*h := by
  let i := index o h a
  let j := index o h b
  let A := edge o h i
  let B := edge o h j
  have good := valid_test o hp mf hf
  have ij : i≤j := Int.floor_mono ((div_le_div_iff_of_pos_right hp).mpr (sub_le_sub_right ord _))
  have equal := consecutive o hp mf hf i ((j-i).toNat)
  rw [show i+(↑(j-i).toNat:ℤ)=j by omega] at equal
  change (∫ z in A..B,binTest o h f z)=∫ z in A..B,f z at equal
  have split {g : ℝ→ℝ} (mg : Measurable g) (bg : ∀ x,g x∈Icc 0 1) :
      (∫ z in A..a,g z)+(∫ z in a..b,g z)=(∫ z in A..B,g z)+∫ z in B..b,g z := by
    rw [integral_add_adjacent_intervals (locally_integrable mg bg _ _) (locally_integrable mg bg _ _),
      integral_add_adjacent_intervals (locally_integrable mg bg _ _) (locally_integrable mg bg _ _)]
  have left : A≤a ∧ a≤A+h := limits o hp a
  have right : B≤b ∧ b≤B+h := limits o hp b
  have fa := between mf hf left.1
  have fb := between mf hf right.1
  have ga := between good.1 good.2 left.1
  have gb := between good.1 good.2 right.1
  have fe := split mf hf
  have ge := split good.1 good.2
  exact abs_le.mpr ⟨by linarith only [fe,ge,equal,fa.1,fa.2,ga.1,ga.2,fb.1,fb.2,gb.1,gb.2,left.2,right.2],
    by linarith only [fe,ge,equal,fa.1,fa.2,ga.1,ga.2,fb.1,fb.2,gb.1,gb.2,left.2,right.2]⟩

theorem averaged_bin_error (o : ℝ) {h r : ℝ} (hp : 0<h) (rp : 0<r) {f : ℝ→ℝ}
    (mf : Measurable f) (hf : ∀ x,f x∈Icc 0 1) (x : ℝ) :
    |average r (binTest o h f) x-average r f x|≤h/r := by
  have bd := window_error o hp mf hf (show x-r≤x+r by linarith)
  rw [UniformSmoothing.average,UniformSmoothing.average,←sub_div,abs_div,abs_of_pos (show 0<2*r by positivity),div_le_div_iff₀ (by positivity) rp]
  nlinarith only [mul_le_mul_of_nonneg_right bd rp.le]

/-- First add uniform noise of radius `r`, then draw a fresh uniform point
in the observed bin of width `h`. -/
def reconstructedLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω→ℝ)
    (o h r : ℝ) := smoothedLaw (smoothedLaw μ X r) (midpoint o h) (h/2)

theorem reconstructed_test_distance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω→ℝ} (mx : Measurable X) (o : ℝ) {h r : ℝ}
    (hp : 0<h) (rp : 0<r) {f : ℝ→ℝ} (mf : Measurable f) (hf : ∀ x,f x∈Icc 0 1) :
    |(∫ z,f z ∂reconstructedLaw μ X o h r) - ∫ z,f z ∂smoothedLaw μ X r| ≤ h/r := by
  letI := smoothed_probability (μ:=μ) mx rp
  have good := valid_test o hp mf hf
  rw [reconstructedLaw, smoothed_integral (midpoint_measurable o h) (half_pos hp) mf hf]
  change |(∫ z,binTest o h f z ∂smoothedLaw μ X r)-∫ z,f z ∂smoothedLaw μ X r| ≤ h/r
  rw [smoothed_integral mx rp good.1 good.2, smoothed_integral mx rp mf hf]
  have integ {g : ℝ→ℝ} (mg : Measurable g) (hg : ∀ x,g x∈Icc 0 1) :
      Integrable (fun w => UniformSmoothing.average r g (X w)) μ := by
    apply (integrable_const (1:ℝ)).mono' (((average_continuous rp mg hg).measurable.comp mx).aestronglyMeasurable)
    exact ae_of_all _ fun w => by
      simpa [Real.norm_eq_abs,abs_of_nonneg (average_range rp mg hg (X w)).1] using (average_range rp mg hg (X w)).2
  rw [← integral_sub (integ good.1 good.2) (integ mf hf)]
  apply MeasureTheory.abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ _ : Ω,h/r ∂μ := integral_mono ((integ good.1 good.2).sub (integ mf hf)).abs
      (integrable_const _) (fun w => averaged_bin_error o hp rp mf hf (X w))
    _ = _ := by simp

private theorem testBound_of_real {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {d : ℝ} (hd : 0≤d) (h : ∀ f : ℝ→ℝ, Measurable f → (∀ x,f x∈Icc 0 1) →
      (∫ x,f x ∂P) - ∫ x,f x ∂Q ≤ d) : TestBound P Q (ENNReal.ofReal d) := by
  intro f mf bound
  let g (x : ℝ) := (f x).toReal
  have bg (x : ℝ) : g x∈Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg,by simpa [g] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) (bound x)⟩
  have bd := h g mf.ennreal_toReal bg
  have nonneg : 0≤∫ x,g x ∂Q := integral_nonneg (fun x => (bg x).1)
  rw [real_test_integral mf bound,real_test_integral mf bound,←ENNReal.ofReal_add nonneg hd]
  apply ENNReal.ofReal_le_ofReal
  change (∫ x,g x ∂P) ≤ (∫ x,g x ∂Q)+d
  linarith

/-- The discrepancy bound holds in both directions for every bounded test. -/
theorem reconstructed_test_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω→ℝ} (mx : Measurable X) (o : ℝ) {h r : ℝ}
    (hp : 0<h) (rp : 0<r) :
    TestBound (reconstructedLaw μ X o h r) (smoothedLaw μ X r) (ENNReal.ofReal (h/r)) ∧
    TestBound (smoothedLaw μ X r) (reconstructedLaw μ X o h r) (ENNReal.ofReal (h/r)) := by
  letI := smoothed_probability (μ:=μ) mx rp
  letI : IsProbabilityMeasure (reconstructedLaw μ X o h r) :=
    smoothed_probability (midpoint_measurable o h) (half_pos hp)
  constructor
  · apply testBound_of_real (div_nonneg hp.le rp.le)
    intro f mf hf
    exact (le_abs_self _).trans (reconstructed_test_distance mx o hp rp mf hf)
  · apply testBound_of_real (div_nonneg hp.le rp.le)
    intro f mf hf
    rw [← neg_sub]
    exact (neg_le_abs _).trans (reconstructed_test_distance mx o hp rp mf hf)

end
end GameUniqueness.EquilibriumCertificates.ObservationBins
