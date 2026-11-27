import MatrixGames.UniformAuxiliaryRowEnergy

/-! Uniform clipped auxiliary row energy in a retained block of at most
one Gaussian coordinate plus n^(4/5) heavy coordinates. -/
namespace GameUniqueness.AuxiliaryRowEnergy
open MeasureTheory ProbabilityTheory Real Residual Set Filter
open scoped BigOperators NNReal Topology

private theorem entropy_eventually {c : ℝ} (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (d:ℝ) ≤ (n:ℝ)^(4/5:ℝ)+1 →
      d*log ((2*n^3+1:ℕ):ℝ) ≤ n*c := by
  have small := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/5 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [small.eventually_le_const (by positivity : 0<c/8),eventually_ge_atTop 3] with n sm hn
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have af : 1 ≤ (n:ℝ)^(4/5:ℝ) := Real.one_le_rpow n1 (by norm_num)
  intro d hd
  have lb : log ((2*n^3+1:ℕ):ℝ) ≤ 4*log (n:ℝ) := by
    rw [show (4:ℝ)*log (n:ℝ) = log ((n:ℝ)^4) from (Real.log_pow (n:ℝ) 4).symm]
    apply Real.log_le_log (by positivity)
    push_cast
    have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ (n:ℝ)^3 by positivity),
      show 1 ≤ (n:ℝ)^3 by exact one_le_pow₀ n1]
  change log n/(n:ℝ)^(1/5:ℝ) ≤ c/8 at sm
  have logb := (div_le_iff₀ (rpow_pos_of_pos np _)).mp sm
  calc
    _ ≤ (2*(n:ℝ)^(4/5:ℝ))*(4*log n) := mul_le_mul (by linarith : (d:ℝ) ≤ 2*(n:ℝ)^(4/5:ℝ)) lb
      (log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*n^3+1))) (by positivity)
    _ ≤ (2*(n:ℝ)^(4/5:ℝ))*(4*((c/8)*(n:ℝ)^(1/5:ℝ))) := by gcongr
    _ = n*c := by
      rw [show (2*(n:ℝ)^(4/5:ℝ))*(4*((c/8)*(n:ℝ)^(1/5:ℝ))) =
        ((n:ℝ)^(4/5:ℝ)*(n:ℝ)^(1/5:ℝ))*c by ring,←rpow_add np]
      norm_num

/-- Any lower bound on the one-row clipped mean at a fixed cutoff lifts
uniformly to the full sphere in every retained block. -/
theorem eventual_fixed {q A D : ℝ} (hq : q<A) (hd : 0<D) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (J : Type*) [Fintype J], (Fintype.card J:ℝ) ≤ (n:ℝ)^(4/5:ℝ)+1 →
      ∀ (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)],
      (∀ j, MemLp id 2 (ν j)) → (∀ j, ∫ x : ℝ, x^2 ∂ν j = 1) →
      (∀ w, energy w=1 → A ≤ ∫ r, (Shape.clip D (dot r w))^2 ∂Measure.pi ν) →
      (Measure.pi fun _ : Fin n => Measure.pi ν).real
        {M | ∃ w, energy w=1 ∧ energy (fun i => Shape.clip D (dot (M i) w)) ≤ n*q} ≤
        exp (-(n:ℝ)*c) + 2/n := by
  let g := (A-q)/4
  have hg : 0<g := by dsimp [g]; linarith
  let c := g^2/(4*D^4)
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  have ng := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hg).eventually_ge_atTop (2*D)
  filter_upwards [entropy_eventually hc,ng,eventually_ge_atTop 1] with n ent ng hn
  intro J _ d ν _ L var avg
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have nn : 0<n := by omega
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have H := all_of_means ν L var n (n^3) nn (pow_pos nn _)
    (D := D) (a := q+g) (q := q) (gap := g) (u := (n:ℝ)^3) hd hg.le (by positivity)
    (fun w hw => (show q+g+g ≤ A by dsimp [g]; linarith).trans (avg w hw)) (by push_cast; field_simp; nlinarith only [ng])
  have prod : (((2*n^3+1:ℕ):ℝ))^(Fintype.card J)*exp (-(n:ℝ)*g^2/(2*D^4)) ≤ exp (-(n:ℝ)*c) := by
    rw [← Real.exp_log (show 0 < ((2*n^3+1:ℕ):ℝ) by positivity),←Real.exp_nat_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e := ent (Fintype.card J) d
    change _ ≤ _ at e
    have eqn : -(n:ℝ)*g^2/(2*D^4) = -2*n*c := by dsimp [c]; ring
    rw [eqn]
    linarith
  have car : (Fintype.card J:ℝ) ≤ 2*n := by
    have := rpow_le_rpow_of_exponent_le n1 (show (4/5:ℝ)≤1 by norm_num)
    rw [rpow_one] at this; linarith
  exact H.trans (add_le_add prod (by
    apply (div_le_div_iff₀ (pow_pos np 3) np).2
    nlinarith only [mul_le_mul_of_nonneg_right car (sq_nonneg (n:ℝ))]))

/-- The cutoff and rate are independent of the heavy set, its size, its
coordinate laws, and the direction chosen after observing the matrix. -/
theorem eventual_energy (b : ℝ≥0) {q : ℝ} (hq : q<1/2) :
    ∃ D c : ℝ, 0<D ∧ 0<c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (J : Type*) [Fintype J], (Fintype.card J:ℝ) ≤ (n:ℝ)^(4/5:ℝ)+1 →
      ∀ (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)],
      (∀ j, MeasurePreserving (fun t : ℝ => -t) (ν j) (ν j)) →
      (∀ j, MemLp id 2 (ν j)) → (∀ j, ∫ x : ℝ, x ∂ν j = 0) →
      (∀ j, ∫ x : ℝ, x^2 ∂ν j = 1) → (∀ j, HasSubgaussianMGF id b (ν j)) →
      (Measure.pi fun _ : Fin n => Measure.pi ν).real
        {A | ∃ w, energy w=1 ∧ energy (fun i => Shape.clip D (dot (A i) w)) ≤ n*q} ≤
        exp (-(n:ℝ)*c) + 2/n := by
  let g := (1/2-q)/4
  have hg : 0<g := by dsimp [g]; linarith
  let D := sqrt (24*exp ((b:ℝ)/2)/g)
  have hd : 0<D := by dsimp [D]; positivity
  have dsq : D^2 = 24*exp ((b:ℝ)/2)/g := sq_sqrt (by positivity)
  have r : (24/D^2)*exp ((b:ℝ)/2)=g := by
    rw [dsq]; field_simp; ring
  obtain ⟨c,hc,lim⟩ := eventual_fixed (q := q) (A := 1/2-g) (by dsimp [g]; linarith) hd
  refine ⟨D,c,hd,hc,?_⟩
  filter_upwards [lim] with n h
  intro J _ d ν _ sym L cent var sg
  exact h J d ν L var fun w hw => by
    have H := mean_energy ν sym L cent var sg w hw hd
    rwa [r] at H

end GameUniqueness.AuxiliaryRowEnergy
