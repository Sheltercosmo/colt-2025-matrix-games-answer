import MatrixGames.EquilibriumCertificates.AdaptiveExperiment

/-! # A lower bound for adaptive learning before the first observation

A positive and a negative premium on one row require incompatible row
recommendations. Before the first query a rule can only use its private seed.
Both alternative experiments therefore constrain the same probability law.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators NNReal

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
noncomputable section
variable {n m : ℕ} {A : Fin n → Fin m → ℝ} {c : ℝ≥0}

def noiseless (A : Fin n → Fin m → ℝ) (c : ℝ≥0) : CellLaws A c where
  marginal a := Measure.dirac (A a.1 a.2)
  probability _ := inferInstance
  mean a := by simp
  proxy a := by
    constructor
    · intro t
      exact integrable_dirac
    · intro t
      simp [mgf]
      positivity

/-- A matrix paying a constant premium on one distinguished row. -/
def premium (i : Fin n) (M : ℝ) (k : Fin n) (_ : Fin m) := if k=i then M else 0

private theorem premium_baseline (i : Fin n) (M : ℝ) (p : Fin n → ℝ) {q : Fin m → ℝ}
    (hq : IsStrategy q) : baseline (premium i M) p q = p i * M := by
  simp [baseline, rowPay, premium, ← Finset.mul_sum, hq.2, mul_ite]

theorem good_positive_premium {ε : ℝ} (hε : 0 < ε) (i : Fin n)
    {p : Fin n → ℝ} {q : Fin m → ℝ} (h : Good (premium i (4*ε)) ε p q) : 1/2 < p i := by
  have hrow := h.2.2.1 i
  rw [premium_baseline _ _ _ h.2.1] at hrow
  simp [rowPay, premium, ← Finset.mul_sum, h.2.1.2] at hrow
  by_contra! hbad
  nlinarith [mul_le_mul_of_nonneg_right hbad hε.le]

theorem good_negative_premium {ε : ℝ} (hε : 0 < ε) {i j : Fin n} (hij : j ≠ i)
    {p : Fin n → ℝ} {q : Fin m → ℝ} (h : Good (premium i (-(4*ε))) ε p q) : p i ≤ 1/2 := by
  have hrow := h.2.2.1 j
  rw [premium_baseline _ _ _ h.2.1] at hrow
  simp [rowPay, premium, hij] at hrow
  by_contra! hbad
  nlinarith [mul_lt_mul_of_pos_right hbad hε]

private def seedPast (z : ℝ) : Past := (z, fun _ => 0)

private theorem seed_set_probability {B : Fin n → Fin m → ℝ} (E : CellLaws B c)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (law E) ((fun ω => ω none) ⁻¹' S) = (volume.restrict (Ioc (0:ℝ) 1)) S := by
  rw [← Measure.map_apply (measurable_pi_apply (none : Index n m)) hS, marginal_map]
  rfl

private theorem seed_direct_error {P : Rule n m} {ε δ : ℝ} (hc : globallyCorrect P c ε δ)
    (B : Fin n → Fin m → ℝ) {S : Set ℝ} (hm : MeasurableSet S)
    (hS : ∀ z ∈ S, P.halt 0 (seedPast z) = true ∧
      ¬Good B ε (P.advice 0 (seedPast z)).1 (P.advice 0 (seedPast z)).2) :
    (volume.restrict (Ioc (0:ℝ) 1)) S ≤ ENNReal.ofReal δ := by
  let E := noiseless B c
  rw [← seed_set_probability E hm]
  apply le_trans (measure_mono ?_) (hc B E).2
  intro ω hω
  obtain ⟨halt, bad⟩ := hS (ω none) hω
  exact ⟨0, ⟨halt, fun j => Fin.elim0 j⟩, bad⟩

theorem zero_query_probability_le {P : Rule n m} {ε δ : ℝ} (hc : globallyCorrect P c ε δ)
    (hε : 0 < ε) {i j : Fin n} (hij : j ≠ i) (E : CellLaws A c) :
    (law E) {ω | stops P 0 ω} ≤ 2 * ENNReal.ofReal δ := by
  let H := {z | P.halt 0 (seedPast z) = true}
  let L := {z | (P.advice 0 (seedPast z)).1 i ≤ 1/2}
  have hpast : Measurable seedPast := measurable_id.prodMk measurable_const
  have hmH : MeasurableSet H := ((P.halt_m 0).comp hpast) (measurableSet_singleton _)
  have hmL : MeasurableSet L := measurableSet_le
    (((P.advice_m 0).comp hpast).fst.eval (a:=i)) measurable_const
  have h₁ := seed_direct_error hc (premium i (4*ε)) (hmH.inter hmL) (by
    intro z hz
    exact ⟨hz.1, fun hg => not_lt_of_ge hz.2 (good_positive_premium hε i hg)⟩)
  have h₂ := seed_direct_error hc (premium i (-(4*ε))) (hmH.inter hmL.compl) (by
    intro z hz
    exact ⟨hz.1, fun hg => hz.2 (good_negative_premium hε hij hg)⟩)
  change (law E) ((fun ω => ω none) ⁻¹' H) ≤ _
  rw [seed_set_probability E hmH, two_mul]
  have eq : (H ∩ L) ∪ (H ∩ Lᶜ) = H := by ext; simp [← and_or_left]
  calc
    _ = (volume.restrict (Ioc (0:ℝ) 1)) ((H ∩ L) ∪ (H ∩ Lᶜ)) := by rw [eq]
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add h₁ h₂)

private theorem measure_query_le_expected (P : Rule n m) (E : CellLaws A c) :
    (law E) {ω | ¬stops P 0 ω} ≤ expected P E := by
  classical
  let S := {ω | ¬stops P 0 ω}
  have hm : MeasurableSet S := (stops_measurable P 0).compl
  calc
    _ = ∫⁻ ω, S.indicator (fun _ => (1:ℝ≥0∞)) ω ∂law E := by
      rw [lintegral_indicator hm]; simp [S]
    _ ≤ _ := by
      apply lintegral_mono
      intro ω
      by_cases h : ω ∈ S
      · rw [indicator_of_mem h]
        unfold count
        have h0 : ∀ j : Fin (0+1), ¬stops P j ω := by
          intro j
          simpa using (show ¬ stops P 0 ω from h)
        simpa only [if_pos h0] using
          (ENNReal.le_tsum (f := fun t : ℕ => if ∀ j : Fin (t+1), ¬stops P j ω
            then (1:ℝ≥0∞) else 0) 0)
      · rw [indicator_of_not_mem h]; exact zero_le _

/-- A uniform finite-confidence lower bound on the actual expected stopping
time of every globally correct procedure, valid at every matrix. -/
theorem expected_ge_one_sub_two_error {P : Rule n m} {ε δ : ℝ}
    (hc : globallyCorrect P c ε δ) (hε : 0 < ε) {i j : Fin n} (hij : j ≠ i)
    (E : CellLaws A c) : 1 - 2 * ENNReal.ofReal δ ≤ expected P E := by
  have h := zero_query_probability_le hc hε hij E
  have hm := measure_query_le_expected P E
  apply tsub_le_iff_right.mpr
  calc
    1 = (law E) {ω | ¬stops P 0 ω} + (law E) {ω | stops P 0 ω} := by
      have hsum := measure_add_measure_compl (μ:=law E) (stops_measurable P 0)
      rw [measure_univ, add_comm] at hsum
      exact hsum.symm
    _ ≤ _ := add_le_add hm h

theorem pointwise_ge_one_sub_two_error (A : Fin n → Fin m → ℝ) {ε δ : ℝ}
    (hε : 0<ε) {i j : Fin n} (hij : j ≠ i) :
    1 - 2 * ENNReal.ofReal δ ≤ pointwise A c ε δ := by
  apply le_iInf
  intro P
  exact (expected_ge_one_sub_two_error P.2 hε hij (noiseless A c)).trans
    (le_iSup (fun E : CellLaws A c => expected P.1 E) (noiseless A c))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
