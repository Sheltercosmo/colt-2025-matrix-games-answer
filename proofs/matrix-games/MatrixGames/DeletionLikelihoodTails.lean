import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open MeasureTheory
namespace GameUniqueness.DeletionTail

/-- Falling-factorial deletion and rising-factorial addition likelihoods,
in the coordinates q=1-K/n and f=fresh-row pass probability. -/
noncomputable def down (n r : ℕ) (q f : ℝ) :=
  ∏ j ∈ Finset.range r, max 0 (q - (j:ℝ)/n) / ((1-(j:ℝ)/n)*f)
noncomputable def up (n r : ℕ) (q f : ℝ) :=
  ∏ j ∈ Finset.range r, f / ((q+(j+1:ℝ)/n)/(1+(j+1:ℝ)/n))

private theorem favors_down {n r : ℕ} {h q f : ℝ} (hn : 0 < (n:ℝ)) (hh : 0 < h)
    (h1 : h ≤ 1) (hf : 0 < f) (hf1 : f ≤ 1) (hr : (r:ℝ) ≤ n*h/4) (bad : f+h ≤ q) :
    (1+h/2)^r ≤ down n r q f := by
  rw [← Finset.card_range r, ← Finset.prod_const]; simp only [Finset.card_range]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro j hj
  have hjr : (j:ℝ) < r := by exact_mod_cast Finset.mem_range.mp hj
  let z := (j:ℝ)/n
  have hz : z ≤ h/4 := (div_le_iff₀ hn).mpr (by nlinarith only [hjr,hr])
  have hzp : 0 ≤ z := by dsimp [z]; positivity
  change 1+h/2 ≤ max 0 (q-z) / ((1-z)*f)
  apply (le_div_iff₀ (mul_pos (by linarith) hf)).mpr
  calc
    _ ≤ (1+h/2)*f := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using mul_le_mul_of_nonneg_right (show 1-z ≤ 1 by linarith) hf.le
    _ ≤ q-z := by nlinarith only [bad,hz,hh, mul_nonneg hh.le (sub_nonneg.mpr hf1)]
    _ ≤ _ := le_max_right _ _

private theorem favors_up {n r : ℕ} {h q f : ℝ} (hn : 0 < (n:ℝ)) (hh : 0 < h)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : (r:ℝ) ≤ n*h/4) (bad : q+h ≤ f) :
    (1+h/2)^r ≤ up n r q f := by
  rw [← Finset.card_range r, ← Finset.prod_const]; simp only [Finset.card_range]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro j hj
  have hjr : (j:ℝ)+1 ≤ r := by exact_mod_cast Finset.mem_range.mp hj
  let z := ((j:ℝ)+1)/n
  have hz : z ≤ h/4 := (div_le_iff₀ hn).mpr (by nlinarith only [hjr,hr])
  have hzp : 0 < z := by dsimp [z]; positivity
  let a := (q+z)/(1+z)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hag : a ≤ q+z := (div_le_iff₀ (by positivity)).mpr (by
    nlinarith only [mul_nonneg (add_nonneg hq hzp.le) hzp.le])
  change 1+h/2 ≤ f/a
  apply (le_div_iff₀ ha).mpr
  nlinarith only [bad,hag,hz,hh, mul_nonneg hh.le (sub_nonneg.mpr ha1)]

private theorem inverse_power (n : ℕ) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (r : ℕ) (hr : (n:ℝ)*h/4 < r+1) :
    1/(1+h/2)^r ≤ Real.exp (1/4 - n*h^2/16) := by
  have hl : h/4 ≤ Real.log (1+h/2) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg (show 0 ≤ h/2 by linarith))
    apply (le_div_iff₀ (by linarith)).mpr
    nlinarith only [sq_nonneg h, mul_nonneg hh.le (sub_nonneg.mpr h1),hh]
  rw [one_div, ← Real.exp_log (show 0 < 1+h/2 by linarith), ← Real.exp_nat_mul, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_right hr.le hh.le
  nlinarith only [h₁,h₂,h1]

/-- Two exact likelihood bounds imply an explicit, dimension-uniform
deviation bound. Integrability and first moments are visible hypotheses. -/
theorem concentration_of_likelihoods {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Q F : Ω → ℝ) (n : ℕ) (hn : 0 < n)
    (hQ : ∀ x, 0 ≤ Q x ∧ Q x ≤ 1) (hF : ∀ x, 0 < F x ∧ F x ≤ 1)
    (h : ℝ) (hh : 0 < h) (h1 : h ≤ 1)
    (hL : ∀ r ≤ n, Integrable (fun x => down n r (Q x) (F x)) μ ∧
      (∫ x, down n r (Q x) (F x) ∂μ) ≤ 1)
    (hU : ∀ r ≤ n, Integrable (fun x => up n r (Q x) (F x)) μ ∧
      (∫ x, up n r (Q x) (F x) ∂μ) ≤ 1) :
    μ.real {x | h ≤ |Q x-F x|} ≤ 2 * Real.exp (1/4 - n*h^2/16) := by
  let r := ⌊(n:ℝ)*h/4⌋₊
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : (r:ℝ) ≤ n*h/4 := Nat.floor_le (by positivity)
  have hrn : r ≤ n := by exact_mod_cast (show (r:ℝ) ≤ n by nlinarith [mul_le_mul_of_nonneg_left h1 hn'.le])
  let L := fun x => down n r (Q x) (F x)
  let U := fun x => up n r (Q x) (F x)
  let b := (1+h/2)^r
  have hb : 0 < b := by dsimp [b]; positivity
  have hposL (x) : 0 ≤ L x := by
    apply Finset.prod_nonneg
    intro j hj
    have hjn : (j:ℝ) < n := by exact_mod_cast (Finset.mem_range.mp hj).trans_le hrn
    exact div_nonneg (le_max_left _ _) (mul_nonneg (sub_nonneg.mpr
      ((div_le_one hn').mpr hjn.le)) (hF x).1.le)
  have hposU (x) : 0 ≤ U x := by
    apply Finset.prod_nonneg
    intro j _
    have := (hQ x).1
    exact div_nonneg (hF x).1.le (by positivity)
  have mass (g : Ω → ℝ) (hg : Integrable g μ) (hz : ∀ x, 0 ≤ g x)
      (hm : (∫ x, g x ∂μ) ≤ 1) :
      μ.real {x | b ≤ g x} ≤ 1/b := by
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hz) hg b).trans hm
  have cover : {x | h ≤ |Q x-F x|} ⊆ {x | b ≤ L x} ∪ {x | b ≤ U x} := by
    intro x hx
    rcases le_total (F x) (Q x) with hq|hf
    · rw [Set.mem_setOf_eq,abs_of_nonneg (sub_nonneg.mpr hq)] at hx
      exact Or.inl (favors_down hn' hh h1 (hF x).1 (hF x).2 hr (by linarith))
    · rw [Set.mem_setOf_eq,abs_of_nonpos (sub_nonpos.mpr hf)] at hx
      exact Or.inr (favors_up hn' hh (hQ x).1 (hQ x).2 hr (by linarith))
  have hpow := inverse_power n hh h1 r (Nat.lt_floor_add_one _)
  calc
    _ ≤ _ := measureReal_mono cover
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 1/b + 1/b := add_le_add (mass L (hL _ hrn).1 hposL (hL _ hrn).2)
      (mass U (hU _ hrn).1 hposU (hU _ hrn).2)
    _ ≤ _ := by change 1/(1+h/2)^r + 1/(1+h/2)^r ≤ _; linarith only [hpow]

end GameUniqueness.DeletionTail
