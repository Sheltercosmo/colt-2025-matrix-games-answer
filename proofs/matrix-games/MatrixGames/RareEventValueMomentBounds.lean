import MatrixGames.FiniteGameEndpointMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A finite-size endpoint bound suffices on exponentially rare events even
though it leaves open the behavior of the value on typical boards. -/
namespace GameUniqueness
open MeasureTheory Filter
open scoped Topology

private theorem interpolate_one {x s : ℝ} {k : ℕ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hk : s ≤ k) :
    x^s ≤ 1 + x^k := by
  by_cases h : x ≤ 1
  · exact (Real.rpow_le_one hx h hs).trans (le_add_of_nonneg_right (pow_nonneg hx k))
  · rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hk).trans (by linarith)

/-- At second moment at most one, every order up to the endpoint has
a polynomial bound for the *normalized* game value. -/
theorem iid_scaled_moment_polynomial (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (unit : (∫ x, x^2 ∂μ) ≤ 1)
    {n : ℕ} (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) (hns : s ≤ (2*n : ℕ)) :
    let f := fun b => |(n : ℝ) * boardValue hn b|^s
    Integrable f (iidColumns μ n) ∧ ∫ b, f b ∂(iidColumns μ n) ≤ 3*(n : ℝ)^(3*s/2) := by
  let ν := iidColumns μ n
  letI : IsProbabilityMeasure ν := by
    dsimp [ν,iidColumns]
    letI : ∀ _i : Fin n, IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ) :=
      fun _ => Measure.pi.instIsProbabilityMeasure _
    exact Measure.pi.instIsProbabilityMeasure _
  let v := boardValue hn
  let B := Real.sqrt (n : ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hB : 0 < B := Real.sqrt_pos.mpr hn'
  have hp : B^(2*n) = (n:ℝ)^n := by rw [pow_mul,Real.sq_sqrt hn'.le]
  have hB0 := pow_pos hB (2*n)
  have hM := iid_absolute_endpoint_moment μ hn h₂
  have hbnd : (∫ b, |v b|^(2*n) ∂ν) ≤ 2*B^(2*n) := by
    rw [hp]
    apply hM.2.trans
    gcongr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left unit hn'.le
  let g := fun b => (|v b|/B)^s
  let H := fun b => |v b|^(2*n)/B^(2*n)
  have hH : Integrable H ν := hM.1.div_const _
  have hHle : ∫ b, H b ∂ν ≤ 2 := by
    dsimp only [H]; rw [integral_div]; exact (div_le_iff₀ hB0).mpr hbnd
  have hmaj (b) : g b ≤ 1 + H b := by
    simpa only [g,H,div_pow] using interpolate_one (div_nonneg (abs_nonneg (v b)) hB.le) hs hns
  have hgn (b) : 0 ≤ g b := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hB.le) _
  have hg : Integrable g ν :=
    ((integrable_const (1:ℝ)).add hH).mono' (((Real.continuous_rpow_const hs).measurable.comp
      ((continuous_abs.measurable.comp (measurable_boardValue hn)).div_const B)).aestronglyMeasurable)
      (.of_forall fun b => by rw [Real.norm_eq_abs,abs_of_nonneg (hgn b)]; exact hmaj b)
  have hgi : ∫ b, g b ∂ν ≤ 3 := by
    have h := integral_mono hg ((integrable_const (1:ℝ)).add hH) hmaj
    change _ ≤ ∫ b, 1 + H b ∂ν at h
    rw [integral_add (integrable_const _) hH, integral_const] at h
    simpa using h.trans (by simpa using (show 1 + (∫ b, H b ∂ν) ≤ 3 by linarith))
  have hpow : ((n:ℝ)*B)^s = (n:ℝ)^(3*s/2) := by
    rw [mul_comm (n:ℝ) B, show B = (n:ℝ)^(1/2:ℝ) from Real.sqrt_eq_rpow _,
      ← Real.rpow_add_one hn'.ne', ← Real.rpow_mul hn'.le]
    congr 1; ring
  have heq : (fun b => |(n:ℝ)*v b|^s) = fun b => ((n:ℝ)*B)^s * g b := by
    funext b
    rw [← Real.mul_rpow (mul_nonneg hn'.le hB.le) (div_nonneg (abs_nonneg _) hB.le),
      abs_mul, abs_of_pos hn']
    congr 1; field_simp [hB.ne']; ring
  change Integrable (fun b => |(n:ℝ)*v b|^s) ν ∧ _
  rw [heq]
  refine ⟨hg.const_mul _,?_⟩
  rw [integral_const_mul, hpow]
  exact (mul_le_mul_of_nonneg_left hgi (Real.rpow_nonneg hn'.le _)).trans_eq (mul_comm _ 3)

private theorem rare_integral {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (E : Set Ω) (f : Ω → ℝ) (hf : Integrable f ν)
    (hf₂ : Integrable (fun b => (f b)^2) ν) {T : ℝ} (hT : 0 < T) :
    ∫ b in E, f b ∂ν ≤ ν.real E * T + (∫ b, (f b)^2 ∂ν)/T := by
  calc
    _ ≤ ∫ b in E, T + (f b)^2/T ∂ν := by
      apply integral_mono hf.integrableOn ((integrable_const T).add (hf₂.integrableOn.div_const T))
      intro b
      change f b ≤ T + (f b)^2/T
      rw [← sub_le_iff_le_add', le_div_iff₀ hT]
      nlinarith [sq_nonneg (f b - T/2),sq_nonneg T]
    _ ≤ _ := by
      rw [integral_add (integrable_const T) (hf₂.integrableOn.div_const T),
        setIntegral_const, smul_eq_mul, integral_div]
      exact add_le_add_left (div_le_div_of_nonneg_right
        (setIntegral_le_integral hf₂ (.of_forall fun _ => sq_nonneg _)) hT.le) _

/-- Any exponentially rare set of boards contributes a vanishing amount to
every fixed positive moment, using only the single-entry second moment. -/
theorem iid_rare_moment_tendsto_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (unit : (∫ x, x^2 ∂μ) ≤ 1)
    (s : ℝ) (hs : 0 < s) (C c : ℝ) (hc : 0 < c)
    (E : (k : ℕ) → Set (Fin (k+1) → Fin (k+1) → ℝ))
    (hE : ∀ᶠ k in atTop, (iidColumns μ (k+1)).real (E k) ≤ C * Real.exp (-c*(k+1))) :
    Tendsto (fun k : ℕ => ∫ b in E k, |((k+1:ℕ):ℝ)*boardValue (Nat.succ_pos k) b|^s
      ∂(iidColumns μ (k+1))) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlim (a : ℝ) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (c/2)
    (half_pos hc)).comp ht
  have hx : Tendsto (fun k : ℕ => C * Real.exp (-(c/2)*((k+1:ℕ):ℝ)) +
    3 * (((k+1:ℕ):ℝ)^(3*s) * Real.exp (-(c/2)*((k+1:ℕ):ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((hlim 0).const_mul C).add ((hlim (3*s)).const_mul 3)
  apply squeeze_zero' _ _ hx
  · exact .of_forall fun k => integral_nonneg fun b => Real.rpow_nonneg (abs_nonneg _) _
  filter_upwards [hE, ht.eventually_ge_atTop s] with k hEk hk
  let n := k+1
  let t : ℝ := n
  have hn : 0 < n := Nat.succ_pos _
  have ht₀ : 0 ≤ t := Nat.cast_nonneg n
  have hst : s ≤ t := hk
  let ν := iidColumns μ n
  letI : IsProbabilityMeasure ν := by
    dsimp [ν,iidColumns]
    letI : ∀ _i : Fin n, IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ) :=
      fun _ => Measure.pi.instIsProbabilityMeasure _
    exact Measure.pi.instIsProbabilityMeasure _
  let f := fun b => |t*boardValue hn b|^s
  have h₁ := iid_scaled_moment_polynomial μ h₂ unit hn s hs.le (by push_cast; linarith)
  have h₄ := iid_scaled_moment_polynomial μ h₂ unit hn (s*2) (by positivity) (by push_cast; linarith)
  have heq : (fun b => (f b)^2) = fun b => |t*boardValue hn b|^(s*2) := by
    funext b; rw [Real.rpow_mul (abs_nonneg _),Real.rpow_two]
  have hi : Integrable (fun b => (f b)^2) ν := by rw [heq]; exact h₄.1
  have hb : (∫ b, (f b)^2 ∂ν) ≤ 3*t^(3*s) := by
    rw [heq,show 3*s = 3*(s*2)/2 by ring]; exact h₄.2
  let T := Real.exp ((c/2)*t)
  have hT : 0 < T := Real.exp_pos _
  have hEk' : ν.real (E k) ≤ C * Real.exp (-c*t) := by simpa [ν,n,t] using hEk
  calc
    _ ≤ ν.real (E k) * T + (∫ b, (f b)^2 ∂ν)/T :=
      rare_integral ν (E k) f h₁.1 hi hT
    _ ≤ (C * Real.exp (-c*t))*T + (3*t^(3*s))/T :=
      add_le_add (mul_le_mul_of_nonneg_right hEk' hT.le) (div_le_div_of_nonneg_right hb hT.le)
    _ = _ := by
      dsimp only [T]
      change _ = C * Real.exp (-(c/2)*t) + 3*(t^(3*s)*Real.exp (-(c/2)*t))
      rw [mul_assoc,← Real.exp_add, div_eq_mul_inv (3*t^(3*s)) _,← Real.exp_neg,
        show -c*t+c/2*t = -(c/2)*t by ring, ← neg_mul]
      ring

end GameUniqueness
