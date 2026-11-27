import MatrixGames.AtomicNonuniquenessWitnesses
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite-dimensional tail bounds on the original iid board. -/

namespace GameUniqueness

open scoped ENNReal BigOperators
open MeasureTheory

variable {R C : Type*} [Fintype R] [Fintype C]

/-- The maximizer can ensure a payoff strictly greater than the threshold. -/
def guaranteesAbove (A : R → C → ℝ) (t : ℝ) : Prop :=
  ∃ p, IsStrategy p ∧ ∀ j, t < colPay A p j

theorem weighted_strict_lower {I : Type*} [Fintype I] {p x : I → ℝ}
    (hp : IsStrategy p) {t : ℝ} (h : ∀ i, t < x i) :
    t < ∑ i, p i * x i := by
  classical
  have hpos : ∃ i, 0 < p i := by
    by_contra! hall
    have hzero (i : I) : p i = 0 := le_antisymm (hall i) (hp.1 i)
    have hs := hp.2
    simp [hzero] at hs
  obtain ⟨i, hi⟩ := hpos
  have hsum : 0 < ∑ j, p j * (x j - t) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hp.1 j) (sub_nonneg.mpr (h j).le))
      ⟨i, Finset.mem_univ i, mul_pos hi (sub_pos.mpr (h i))⟩
  simp_rw [mul_sub] at hsum
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul] at hsum
  exact sub_pos.mp hsum

/-- At any saddle value the strict-guarantee event has exactly the intended meaning. -/
theorem guaranteesAbove_iff {A : R → C → ℝ} {v t : ℝ} {p : R → ℝ} {q : C → ℝ}
    (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q) :
    guaranteesAbove A t ↔ t < v := by
  constructor
  · rintro ⟨s, hs, hst⟩
    have hl := weighted_strict_lower hq.1 hst
    simp_rw [mul_comm (q _) (colPay A s _)] at hl
    rw [← expectedPay_comm] at hl
    refine hl.trans_le ?_
    calc
      _ ≤ ∑ i, s i * v := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hq.2 i) (hs.1 i)
      _ = v := by rw [← Finset.sum_mul, hs.2, one_mul]
  · intro h
    exact ⟨p, hp.1, fun j => h.trans_le (hp.2 j)⟩

omit [Fintype C] in
theorem column_contains_exceedance {A : R → C → ℝ} {t : ℝ}
    (h : guaranteesAbove A t) (j : C) : ∃ i, t < A i j := by
  obtain ⟨p, hp, hg⟩ := h
  by_contra! hc
  apply (not_lt_of_ge ?_) (hg j)
  calc
    colPay A p j ≤ ∑ i, p i * t := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hc i) (hp.1 i)
    _ = t := by rw [← Finset.sum_mul, hp.2, one_mul]

/-- Deterministic majorant of the positive game's endpoint moment. Only second
moments of individual entries will be needed to integrate the right hand side. -/
theorem endpoint_column_majorant {n : ℕ} {A : Fin n → Fin n → ℝ}
    {p : Fin n → ℝ} {v : ℝ} (hp : RowOptimalAt A v p) (hv : 0 ≤ v) :
    v ^ (2 * n) ≤ ∏ j, ∑ i, (A i j) ^ 2 := by
  classical
  have hbound (j : Fin n) : v ^ 2 ≤ ∑ i, (A i j) ^ 2 := by
    have hex : ∃ i, v ≤ A i j := by
      by_contra! hall
      have hlt := weighted_strict_lower (p := p) (x := fun i => -A i j)
        (t := -v) hp.1 (fun i => neg_lt_neg (hall i))
      simp_rw [mul_neg, Finset.sum_neg_distrib] at hlt
      exact (not_lt_of_ge (hp.2 j)) (neg_lt_neg_iff.mp hlt)
    obtain ⟨i, hi⟩ := hex
    refine (pow_le_pow_left₀ hv hi 2).trans ?_
    exact Finset.single_le_sum (fun k _ => sq_nonneg (A k j)) (Finset.mem_univ i)
  calc
    v ^ (2 * n) = ∏ _ : Fin n, v ^ 2 := by simp [pow_mul]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => sq_nonneg v) (fun j _ => hbound j)

/-- A board is stored by columns; every cell is drawn independently from the real law μ. -/
noncomputable def iidColumns (μ : Measure ℝ) (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ

def aboveEvent (n : ℕ) (t : ℝ) : Set (Fin n → Fin n → ℝ) :=
  {b | guaranteesAbove (fun i j => b j i) t}

/-- Exact finite-size bounds from a prescribed row and independent columns. -/
theorem iid_value_tail_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 0 < n) (t : ℝ) :
    (μ (Set.Ioi t)) ^ n ≤ iidColumns μ n (aboveEvent n t) ∧
    iidColumns μ n (aboveEvent n t) ≤ (1 - (μ (Set.Iic t)) ^ n) ^ n := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let ν := Measure.pi fun _ : Fin n => μ
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let L := Set.univ.pi (fun k : Fin n => if k = i then Set.Ioi t else Set.univ)
  let D := Set.univ.pi (fun _ : Fin n => Set.Iic t)
  have hmL : ν L = μ (Set.Ioi t) := by
    change (Measure.pi fun _ : Fin n => μ) (Set.univ.pi _) = _
    rw [Measure.pi_pi]
    simp [apply_ite μ]
  have hmD : ν D = (μ (Set.Iic t)) ^ n := by
    change (Measure.pi fun _ : Fin n => μ) (Set.univ.pi _) = _
    rw [Measure.pi_pi]
    simp
  have hmDc : ν Dᶜ = 1 - (μ (Set.Iic t)) ^ n := by
    rw [measure_compl (MeasurableSet.univ_pi (fun _ : Fin n => measurableSet_Iic))
      (measure_ne_top ν D), measure_univ, hmD]
  constructor
  · have hsub : Set.univ.pi (fun _ : Fin n => L) ⊆ aboveEvent n t := by
      intro b hb
      refine ⟨pureAction i, isStrategy_pureAction i, fun j => ?_⟩
      have hj : b j ∈ L := hb j (Set.mem_univ j)
      have hji := hj i (Set.mem_univ i)
      have hgt : t < b j i := by simpa using hji
      simpa [colPay, pureAction, ite_mul] using hgt
    have hmass : iidColumns μ n (Set.univ.pi (fun _ : Fin n => L)) =
        (μ (Set.Ioi t)) ^ n := by
      change (Measure.pi fun _ : Fin n => ν) (Set.univ.pi _) = _
      simp [hmL]
    rw [← hmass]
    exact measure_mono hsub
  · have hsub : aboveEvent n t ⊆ Set.univ.pi (fun _ : Fin n => Dᶜ) := by
      intro b hb j _ hj
      obtain ⟨k, hk⟩ := column_contains_exceedance hb j
      exact (not_lt_of_ge (hj k (Set.mem_univ k))) hk
    have hmass : iidColumns μ n (Set.univ.pi (fun _ : Fin n => Dᶜ)) =
        (1 - (μ (Set.Iic t)) ^ n) ^ n := by
      change (Measure.pi fun _ : Fin n => ν) (Set.univ.pi _) = _
      simp [hmDc]
    rw [← hmass]
    exact measure_mono hsub

theorem column_marginal (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ => x i)
      (Measure.pi fun _ : Fin n => μ) μ := by
  classical
  refine ⟨measurable_pi_apply i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have he : (fun x : Fin n → ℝ => x i) ⁻¹' s =
      Set.univ.pi (fun j : Fin n => if j = i then s else Set.univ) := by
    ext x
    constructor
    · intro hx j _
      by_cases h : j = i
      · simpa [h] using hx
      · simp [h]
    · intro hx
      simpa using hx i (Set.mem_univ i)
  rw [he, Measure.pi_pi]
  simp [apply_ite μ]

/-- Exact integral and integrability of the endpoint majorant. -/
theorem endpoint_majorant_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    (h₂ : Integrable (fun x : ℝ => x ^ 2) μ) :
    let H := fun b : Fin n → Fin n → ℝ => ∏ j, ∑ i, (b j i) ^ 2
    Integrable H (iidColumns μ n) ∧
      ∫ b, H b ∂(iidColumns μ n) = (n * (∫ x, x ^ 2 ∂μ)) ^ n := by
  classical
  let ν := Measure.pi fun _ : Fin n => μ
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let g := fun x : Fin n → ℝ => ∑ i, (x i) ^ 2
  have hint (i : Fin n) : Integrable (fun x : Fin n → ℝ => (x i) ^ 2) ν :=
    ((column_marginal μ i).integrable_comp h₂.1).mpr h₂
  have hsum : Integrable g ν :=
    integrable_finset_sum _ (fun i _ => hint i)
  have hval (i : Fin n) : (∫ x : Fin n → ℝ, (x i) ^ 2 ∂ν) = ∫ t, t ^ 2 ∂μ := by
    have h := column_marginal μ i
    rw [← h.map_eq]
    exact (integral_map h.measurable.aemeasurable
      (f := fun x : ℝ => x ^ 2) (by rw [h.map_eq]; exact h₂.1)).symm
  have hsumval : (∫ x, g x ∂ν) = n * (∫ t, t ^ 2 ∂μ) := by
    dsimp [g]
    rw [integral_finset_sum _ (fun i _ => hint i)]
    simp [hval]
  letI : MeasureSpace (Fin n → ℝ) := ⟨ν⟩
  haveI : IsProbabilityMeasure (volume : Measure (Fin n → ℝ)) :=
    (inferInstance : IsProbabilityMeasure ν)
  constructor
  · exact Integrable.fintype_prod (f := fun _ : Fin n => g) (fun _ => hsum)
  · rw [← hsumval]
    exact (integral_fintype_prod_eq_pow (Fin n) g).trans (by rw [Fintype.card_fin]; rfl)

end GameUniqueness
