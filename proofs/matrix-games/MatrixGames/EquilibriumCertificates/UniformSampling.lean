import MatrixGames.EquilibriumCertificates.SupportEnvelope
import Mathlib.Probability.Moments.SubGaussian

/-! A fixed-budget, globally valid procedure using the observable cell averages.
Only within-cell independence is needed for this upper bound. -/

namespace GameUniqueness.EquilibriumCertificates
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
variable {R C : Type*} [Fintype R] [Fintype C]

private theorem weighted_shift {ι : Type*} [Fintype ι] {w x y : ι → ℝ}
    (hw : IsStrategy w) {r : ℝ} (h : ∀ i, x i ≤ y i + r) :
    ∑ i, w i * x i ≤ (∑ i, w i * y i) + r := calc
  _ ≤ ∑ i, w i * (y i + r) := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (hw.1 i)
  _ = _ := by simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul]

theorem perturbation_regret {A B : R → C → ℝ} {p : R → ℝ} {q : C → ℝ} {r v : ℝ}
    (hp : RowOptimalAt B v p) (hq : ColOptimalAt B v q)
    (h : ∀ i j, |A i j - B i j| ≤ r) : Good A (2 * r) p q := by
  have rowAB (i) : rowPay A q i ≤ rowPay B q i + r := by
    simpa only [rowPay, mul_comm] using weighted_shift hq.1
      (x := A i) (y := B i) (fun j => by linarith [(abs_le.mp (h i j)).2])
  have rowBA (i) : rowPay B q i ≤ rowPay A q i + r := by
    simpa only [rowPay, mul_comm] using weighted_shift hq.1
      (x := B i) (y := A i) (fun j => by linarith [(abs_le.mp (h i j)).1])
  have colBA (j) : colPay B p j ≤ colPay A p j + r :=
    weighted_shift hp.1 (x := fun i => B i j) (y := fun i => A i j)
      (fun i => by linarith [(abs_le.mp (h i j)).1])
  have lo := weighted_shift hp.1 rowBA
  have hi := weighted_shift hp.1 rowAB
  change baseline B p q ≤ baseline A p q + r at lo
  change baseline A p q ≤ baseline B p q + r at hi
  rw [saddle_baseline hp hq] at lo hi
  exact ⟨hp.1, hq.1, fun i => by linarith [rowAB i, hq.2 i],
    fun j => by linarith [colBA j, hp.2 j]⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma neg_proxy {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) :
    HasSubgaussianMGF (fun ω => -X ω) c μ where
  integrable_exp_mul t := by simpa [mul_neg, neg_mul] using h.integrable_exp_mul (-t)
  mgf_le t := by simpa [mgf, mul_neg, neg_mul, neg_sq] using h.mgf_le (-t)

noncomputable def empiricalBoard {k : ℕ} (Y : R → C → Fin k → Ω → ℝ) (ω : Ω) :
    R → C → ℝ := fun i j => (∑ t, Y i j t ω) / k

omit [IsProbabilityMeasure μ] in
private theorem sum_tail {k : ℕ} {X : Fin k → Ω → ℝ} {c : ℝ≥0} {a : ℝ}
    (hi : iIndepFun X μ) (hg : ∀ t, HasSubgaussianMGF (X t) c μ) (ha : 0 ≤ a) :
    μ.real {ω | a ≤ ∑ t, X t ω} ≤ exp (-a^2 / (2 * (k:ℝ) * c)) := by
  have g := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (s := Finset.univ) (c := fun _ => c) (fun t _ => hg t) ha
  simpa [nsmul_eq_mul, mul_assoc] using g

theorem cell_average_tail {k : ℕ} (hk : 0 < k) (Y : Fin k → Ω → ℝ) (m : ℝ)
    {r : ℝ} (hr : 0 ≤ r) {c : ℝ≥0} (hc : 0 < c)
    (hi : iIndepFun (fun t ω => Y t ω - m) μ)
    (hg : ∀ t, HasSubgaussianMGF (fun ω => Y t ω - m) c μ) :
    μ.real {ω | r < |(∑ t, Y t ω) / k - m|} ≤
      2 * exp (-(k:ℝ) * r^2 / (2 * c)) := by
  let X := fun t ω => Y t ω - m
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hcr : 0 < (c:ℝ) := by exact_mod_cast hc
  have hneg : iIndepFun (fun t ω => -X t ω) μ :=
    hi.comp (fun _ v => -v) (fun _ => measurable_neg)
  have plus := sum_tail hi hg (mul_nonneg hkr.le hr)
  have minus := sum_tail hneg (fun t => neg_proxy (hg t)) (mul_nonneg hkr.le hr)
  have frac : -((k:ℝ)*r)^2 / (2*k*c) = -(k:ℝ)*r^2 / (2*c) := by
    field_simp
    ring
  rw [frac] at plus minus
  let E := {ω | (k:ℝ)*r ≤ ∑ t, X t ω}
  let F := {ω | (k:ℝ)*r ≤ ∑ t, -X t ω}
  have sub : {ω | r < |(∑ t, Y t ω) / k - m|} ⊆ E ∪ F := by
    intro ω hω
    have hs : ∑ t, X t ω = (∑ t, Y t ω) - k*m := by simp [X, Finset.sum_sub_distrib]
    change r < |(∑ t, Y t ω) / k - m| at hω
    rcases lt_abs.mp hω with h | h
    · left
      change _ ≤ ∑ t, X t ω
      rw [hs]
      have h' : (m + r) * k < ∑ t, Y t ω := (lt_div_iff₀ hkr).mp (by linarith)
      linarith
    · right
      change _ ≤ ∑ t, -X t ω
      rw [Finset.sum_neg_distrib, hs]
      have h' : (∑ t, Y t ω) < (m - r) * k := (div_lt_iff₀ hkr).mp (by linarith)
      linarith
  exact (measureReal_mono sub).trans <| (measureReal_union_le E F).trans (by
    change μ.real E + μ.real F ≤ _
    linarith)

theorem empirical_solver_error [Nonempty R] [Nonempty C] {k : ℕ} (hk : 0 < k)
    (A : R → C → ℝ) (Y : R → C → Fin k → Ω → ℝ) {ε : ℝ} (hε : 0 < ε)
    {c : ℝ≥0} (hc : 0 < c)
    (hi : ∀ i j, iIndepFun (fun t ω => Y i j t ω - A i j) μ)
    (hg : ∀ i j t, HasSubgaussianMGF (fun ω => Y i j t ω - A i j) c μ) :
    μ.real {ω | ¬ Good A ε (Selector.p (empiricalBoard Y ω)) (Selector.q (empiricalBoard Y ω))}
      ≤ (Fintype.card R : ℝ) * Fintype.card C *
        (2 * exp (-(k:ℝ) * (ε/2)^2 / (2*c))) := by
  classical
  let E (a : R × C) := {ω | ε/2 < |empiricalBoard Y ω a.1 a.2 - A a.1 a.2|}
  have sub : {ω | ¬ Good A ε (Selector.p (empiricalBoard Y ω)) (Selector.q (empiricalBoard Y ω))}
      ⊆ ⋃ a, E a := by
    intro ω hω
    by_contra h
    have notE (i : R) (j : C) : ω ∉ E (i,j) := fun ha => h (Set.mem_iUnion.mpr ⟨(i,j),ha⟩)
    have close (i : R) (j : C) : |A i j - empiricalBoard Y ω i j| ≤ ε/2 := by
      rw [abs_sub_comm]
      exact le_of_not_gt (notE i j)
    obtain ⟨hp,hq⟩ := Selector.optimal (empiricalBoard Y ω)
    exact hω (by simpa only [show 2 * (ε/2) = ε by ring] using perturbation_regret hp hq close)
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  calc
    ∑ a, μ.real (E a) ≤ ∑ _a : R × C, 2 * exp (-(k:ℝ) * (ε/2)^2 / (2*c)) :=
      Finset.sum_le_sum fun a _ => cell_average_tail hk _ _ (by linarith) hc (hi a.1 a.2) (hg a.1 a.2)
    _ = _ := by simp [Fintype.card_prod, mul_assoc]

/-- An explicit confidence budget. The empirical solver uses exactly k observations
per cell, hence n*m*k observations on every sample path. -/
theorem empirical_solver_confidence [Nonempty R] [Nonempty C] {k : ℕ} (hk : 0 < k)
    (A : R → C → ℝ) (Y : R → C → Fin k → Ω → ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {c : ℝ≥0} (hc : 0 < c)
    (budget : 8 * (c:ℝ) * log (2 * Fintype.card R * Fintype.card C / δ) ≤ (k:ℝ) * ε^2)
    (hi : ∀ i j, iIndepFun (fun t ω => Y i j t ω - A i j) μ)
    (hg : ∀ i j t, HasSubgaussianMGF (fun ω => Y i j t ω - A i j) c μ) :
    μ.real {ω | ¬ Good A ε (Selector.p (empiricalBoard Y ω)) (Selector.q (empiricalBoard Y ω))}
      ≤ δ := by
  have hR : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hC : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hcr : 0 < (c:ℝ) := by exact_mod_cast hc
  have hpos : 0 < 2 * (Fintype.card R:ℝ) * Fintype.card C / δ := by positivity
  have hh : -(k:ℝ) * (ε/2)^2 / (2*c) ≤ -log (2 * Fintype.card R * Fintype.card C / δ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [budget]
  have hx := exp_le_exp.mpr hh
  rw [exp_neg, exp_log hpos] at hx
  refine (empirical_solver_error hk A Y hε hc hi hg).trans ?_
  calc
    _ ≤ (Fintype.card R:ℝ) * Fintype.card C *
      (2 * (2 * Fintype.card R * Fintype.card C / δ : ℝ)⁻¹) := by gcongr
    _ = δ := by field_simp; ring

end GameUniqueness.EquilibriumCertificates
