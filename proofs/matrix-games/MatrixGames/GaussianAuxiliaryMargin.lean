import MatrixGames.ResidualMatrixNormBounds

/-! The geometric step in the Gaussian min-max comparison.  A single coupling
controls all candidate directions. Coordinates omitted by the Gaussian
replacement may be filled with zeros in the vector `h`. -/
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace GameUniqueness.GaussianBridge
open Residual

private theorem energy_nn {J : Type*} [Fintype J] (u : J → ℝ) : 0 ≤ energy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem norm_sq {J : Type*} [Fintype J] (u : J → ℝ) :
    length₂ u ^ 2 = energy u := Real.sq_sqrt (energy_nn u)

private theorem dot_le_product {J : Type*} [Fintype J] (u v : J → ℝ) :
    dot u v ≤ length₂ u * length₂ v := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v

/-- Covariance of the bilinear Gaussian process with its auxiliary scalar
minus that of Gordon's auxiliary row-plus-column process. The common
deterministic offset from the retained columns cancels. -/
theorem covariance_gap {I J : Type*} [Fintype I] [Fintype J]
    (w w' : J → ℝ) (y y' : I → ℝ) :
    let r := length₂ w * length₂ w'
    let s := length₂ y * length₂ y'
    0 ≤ (dot w w' * dot y y' + r*s) - (r*dot y y' + s*dot w w') := by
  dsimp only
  nlinarith only [mul_nonneg (sub_nonneg.mpr (dot_le_product w w'))
    (sub_nonneg.mpr (dot_le_product y y'))]

theorem covariance_gap_same_row {I J : Type*} [Fintype I] [Fintype J]
    (w : J → ℝ) (y y' : I → ℝ) :
    let r := length₂ w * length₂ w
    let s := length₂ y * length₂ y'
    dot w w * dot y y' + r*s = r*dot y y' + s*dot w w := by
  have hd : dot w w = length₂ w * length₂ w := by
    simpa [dot, energy, sq] using (norm_sq w).symm
  dsimp only
  rw [hd]
  ring

/-- Squared coordinate-transport cost to the normalized positive part of a
Gaussian. For a coupling with a Gaussian second marginal this is an
admissible cost for the squared Wasserstein distance. -/
noncomputable def cost {n : ℕ} (P : Measure (Fin n × ℝ)) (x : Fin n → ℝ) : ℝ :=
  ∫ t, (sqrt n * x t.1 - sqrt 2 * max t.2 0)^2 ∂P

private theorem uniform_energy {n : ℕ} (hn : 0 < n) (P : Measure (Fin n × ℝ))
    [IsProbabilityMeasure P]
    (idx : ∀ j, (P.map Prod.fst).real {j} = (n:ℝ)⁻¹) (v : Fin n → ℝ) :
    ∫ t : Fin n × ℝ, (sqrt n*v t.1)^2 ∂P = energy v := by
  rw [← integral_map (f := fun j : Fin n => (sqrt n * v j)^2)
    measurable_fst.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    integral_fintype _ Integrable.of_finite]
  have hp : (n:ℝ) ≠ 0 := by positivity
  simp only [idx, smul_eq_mul, mul_pow, sq_sqrt (Nat.cast_nonneg n),
    ←mul_assoc, inv_mul_cancel₀ hp, one_mul, energy]

/-- If a comparison sample admits a cheap coupling, every empirically
separated direction has a definite Euclidean distance from that sample.
The coupling may be chosen after observing the comparison sample. -/
theorem separation_from_coupling {n : ℕ} (hn : 0 < n) (P : Measure (Fin n × ℝ))
    [IsProbabilityMeasure P]
    (idx : ∀ j, (P.map Prod.fst).real {j} = (n:ℝ)⁻¹)
    (u x : Fin n → ℝ) {ε : ℝ}
    (hi : Integrable (fun t : Fin n × ℝ => (sqrt n*u t.1 - sqrt 2*max t.2 0)^2) P)
    (good : cost P u ≤ ε^2/4) (bad : ε^2 ≤ cost P x) :
    ε^2/4 ≤ energy (x-u) := by
  let d := fun t : Fin n × ℝ => sqrt n*(x-u) t.1
  let e := fun t : Fin n × ℝ => sqrt n*u t.1 - sqrt 2*max t.2 0
  have he : Integrable (fun t => (e t)^2) P := hi
  have hd : Integrable (fun t => (d t)^2) P := by
    let mp : MeasurePreserving Prod.fst P (P.map Prod.fst) := ⟨measurable_fst,rfl⟩
    exact (mp.integrable_comp
      (g := fun j : Fin n => (sqrt n*(x-u) j)^2) (measurable_of_finite _).aestronglyMeasurable).2
      Integrable.of_finite
  have hm (t : Fin n × ℝ) : (sqrt n*x t.1 - sqrt 2*max t.2 0)^2 ≤
      2*(d t)^2 + 2*(e t)^2 := by
    have I : sqrt n*x t.1 - sqrt 2*max t.2 0 = d t + e t := by
      simp only [d,e,Pi.sub_apply]; ring
    rw [I]
    nlinarith only [sq_nonneg (d t-e t)]
  have H := integral_mono_of_nonneg (μ := P) (ae_of_all _ fun t =>
      sq_nonneg (sqrt n*x t.1-sqrt 2*max t.2 0))
    ((hd.const_mul 2).add (he.const_mul 2)) (ae_of_all _ hm)
  simp only [Pi.add_apply] at H
  rw [integral_add (hd.const_mul 2) (he.const_mul 2),integral_const_mul,integral_const_mul] at H
  change cost P x ≤ 2*(∫ t : Fin n × ℝ, (sqrt n*(x-u) t.1)^2 ∂P)+2*cost P u at H
  rw [uniform_energy hn P idx] at H
  linarith

/-- The unit direction exposed by the negative coordinates. -/
noncomputable def exposed {J : Type*} [Fintype J] (h : J → ℝ) : J → ℝ :=
  fun j => max (-h j) 0 / length₂ (fun i => max (-h i) 0)

private theorem normalized_energy {J : Type*} [Fintype J] (z : J → ℝ)
    (hp : 0 < length₂ z) : energy (fun i => z i/length₂ z) = 1 := by
  simp only [energy, div_pow, ←Finset.sum_div]
  change energy z / length₂ z ^ 2 = 1
  rw [←norm_sq,div_self (pow_ne_zero _ hp.ne')]

/-- The one-sided Gaussian penalty enjoys a quadratic gap away from its
exposed direction, including vectors with mass on omitted coordinates. -/
theorem penalty {J : Type*} [Fintype J] (h x : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hu : energy x = 1)
    (hp : 0 < length₂ (fun i => max (-h i) 0)) :
    -length₂ (fun i => max (-h i) 0) *
      (1-energy (x-exposed h)/2) ≤ dot h x := by
  let H := length₂ (fun i => max (-h i) 0)
  have he : energy (exposed h) = 1 := normalized_energy _ hp
  have id : energy (x-exposed h) = energy x + energy (exposed h) - 2*dot (exposed h) x := by
    simp only [energy,dot,Pi.sub_apply,Finset.mul_sum,←Finset.sum_add_distrib,
      ←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hd : H*dot (exposed h) x = ∑ i, max (-h i) 0 * x i := by
    rw [dot,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change H*(max (-h i) 0/H*x i) = _
    field_simp [(show H ≠ 0 from hp.ne')]
  have hl : -dot h x ≤ ∑ i, max (-h i) 0*x i := by
    simp only [dot,←Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [←neg_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left (-h i) 0) (hx i)
  rw [←hd] at hl
  rw [hu,he] at id
  change -H*(1-energy (x-exposed h)/2) ≤ _
  nlinarith only [hl, congrArg (fun v : ℝ => H*v) id]

/-- The normalized clipped positive part is an explicit test vector for
the maximization. No coordinate of a negative row contributes to its score. -/
theorem clipped_witness {I : Type*} [Fintype I] (z : I → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hpos : 0 < length₂ (fun i => Shape.clip D (z i))) :
    let b := length₂ (fun i => Shape.clip D (z i))
    ∃ y : I → ℝ, energy y = 1 ∧ (∀ i, 0 ≤ y i ∧ y i ≤ D/b) ∧ b ≤ dot y z := by
  let c := fun i => Shape.clip D (z i)
  let b := length₂ c
  have cn i : 0 ≤ c i := le_min hD (le_max_right _ _)
  have cb i : c i ≤ D := min_le_left _ _
  refine ⟨fun i => c i/b,normalized_energy c hpos,fun i =>
    ⟨div_nonneg (cn i) hpos.le,div_le_div_of_nonneg_right (cb i) hpos.le⟩,?_⟩
  change b ≤ ∑ i, c i / b * z i
  have hl : energy c ≤ ∑ i, c i * z i := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hz : 0 ≤ z i
    · have cz : c i ≤ z i := (min_le_right _ _).trans_eq (max_eq_left hz)
      simpa only [sq] using mul_le_mul_of_nonneg_left cz (cn i)
    · have ci : c i = 0 := by simp [c,Shape.clip,max_eq_right (le_of_not_ge hz),min_eq_right hD]
      simp [ci]
  simp_rw [div_mul_eq_mul_div,←Finset.sum_div]
  apply (le_div_iff₀ hpos).2
  change length₂ c * length₂ c ≤ _
  rwa [←sq,norm_sq]

/-- The finite-sample positive margin for the auxiliary min-max problem.
One coupling works simultaneously for every `x`; the row scores `z` may
depend on the heavy coordinates of `x`. -/
theorem auxiliary_margin {I : Type*} [Fintype I] {n : ℕ} (hn : 0 < n)
    (P : Measure (Fin n × ℝ)) [IsProbabilityMeasure P]
    (idx : ∀ j, (P.map Prod.fst).real {j} = (n:ℝ)⁻¹) (h x : Fin n → ℝ) (z : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hu : energy x = 1)
    {ε D : ℝ} (hD : 0 ≤ D)
    (hpos : 0 < length₂ (fun i => max (-h i) 0))
    (hi : Integrable (fun t : Fin n × ℝ =>
      (sqrt n*exposed h t.1-sqrt 2*max t.2 0)^2) P)
    (good : cost P (exposed h) ≤ ε^2/4) (bad : ε^2 ≤ cost P x)
    (rowpos : 0 < length₂ (fun i => Shape.clip D (z i))) :
    let H := length₂ (fun i => max (-h i) 0)
    let b := length₂ (fun i => Shape.clip D (z i))
    ∃ y : I → ℝ, energy y = 1 ∧ (∀ i, 0 ≤ y i ∧ y i ≤ D/b) ∧
      b-H*(1-ε^2/8) ≤ dot y z + length₂ y*dot h x := by
  obtain ⟨y,hy,hcap,hs⟩ := clipped_witness z hD rowpos
  refine ⟨y,hy,hcap,?_⟩
  have hy' : length₂ y = 1 := by simp [length₂,hy]
  rw [hy',one_mul]
  have sep := separation_from_coupling hn P idx (exposed h) x hi good bad
  have pen := penalty h x hx hu hpos
  nlinarith only [hs,pen,mul_nonneg hpos.le (sub_nonneg.mpr sep)]

end GameUniqueness.GaussianBridge
