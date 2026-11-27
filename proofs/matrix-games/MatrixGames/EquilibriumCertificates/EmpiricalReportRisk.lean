import MatrixGames.EquilibriumCertificates.FiniteReportSymmetrization

/-! The probability that a finite board family is poorly represented by an iid report list. -/
namespace GameUniqueness.EquilibriumCertificates.ReportLottery
open Residual Contraction MeasureTheory Finset Set Filter Real
open scoped BigOperators ENNReal
noncomputable section
variable {n m N : ℕ} {T : Type*} [Fintype T] [Nonempty T]

def empirical (A : Fin n → Fin m → ℝ) (ε : ℝ) (x : Fin N → Report n m) :=
  (∑ i, bit A ε (x i))/N

theorem empirical_measurable (A : Fin n → Fin m → ℝ) (ε : ℝ) :
    Measurable (empirical (N:=N) A ε) := by
  unfold empirical
  apply Measurable.div_const
  apply Finset.measurable_sum; intro i _
  rw [bit_indicator]
  exact (measurable_const.indicator (measurable_errors A ε)).comp (measurable_pi_apply i)

/-- A dimension-only, explicit sample-size test. -/
def enough (n m N : ℕ) (γ : ℝ) := 16 ≤ N*γ^2 ∧
  (traceCount n m N:ℝ)*exp (-(N:ℝ)*γ^2/32) ≤ 1

private theorem peak_le_cost (μ : Measure (Report n m)) [IsProbabilityMeasure μ]
    (A : T → Fin n → Fin m → ℝ) (ε : ℝ) {γ : ℝ} (hg : 0<γ) (hN : enough n m N γ) :
    (∫ x : Fin N → Report n m, peak (fun t => ∑ i, centered μ A ε t (x i)) ∂Measure.pi (fun _ => μ))
      ≤ N*γ/2 := by
  have b := finite_peak_expectation (N:=N) μ A ε (N*γ/4) (γ/4) (by positivity) (by positivity)
  rw [show -(γ/4)*(N*γ/4)+N*(γ/4)^2/2 = -(N:ℝ)*γ^2/32 by ring] at b
  apply b.trans
  rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity : 0<γ/4)]
  exact hN.2.trans (by nlinarith only [hN.1])

private theorem observed_deviation_le (hN : 0<N) (μ : Measure (Report n m))
    (A : T → Fin n → Fin m → ℝ) (ε : ℝ) (x : Fin N → Report n m) (t : T) :
    N*|empirical (A t) ε x - μ.real (errors (A t) ε)| ≤ peak (fun s => ∑ i, centered μ A ε s (x i)) := by
  classical
  let P := (fun s => ∑ i, centered μ A ε s (x i))
  have hi (b : Bool) := Finset.le_sup' P (Finset.mem_univ (t,b))
  change ∀ b, P (t,b) ≤ peak P at hi
  have p := hi true
  have q := hi false
  simp only [P,centered,orient,if_true,Bool.false_eq_true,if_false,Finset.sum_neg_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at p q
  have nz : (N:ℝ) ≠ 0 := by positivity
  rw [← abs_of_nonneg (Nat.cast_nonneg N) (a:=(N:ℝ)),←abs_mul,mul_sub,empirical,
    show (N:ℝ)*((∑ i, bit (A t) ε (x i))/N)=(∑ i, bit (A t) ε (x i)) by field_simp,abs_le]
  exact ⟨neg_le.mp q,p⟩

/-- No dependence on the number of boards in the finite family. -/
theorem finite_bad_probability (μ : Measure (Report n m)) [IsProbabilityMeasure μ]
    (A : T → Fin n → Fin m → ℝ) (ε : ℝ) {γ : ℝ} (hg : 0<γ) (hN : enough n m N γ) :
    (Measure.pi (fun _ : Fin N => μ)) {x | ∃ t, γ < |empirical (A t) ε x - μ.real (errors (A t) ε)|}
    ≤ ENNReal.ofReal (1/2) := by
  classical
  have hn : 0<N := by
    by_contra! h
    have z : N=0 := by omega
    have hh := hN.1
    norm_num [z] at hh
  let P := Measure.pi fun _ : Fin N => μ
  let B := {x : Fin N → Report n m | ∃ t, γ < |empirical (A t) ε x - μ.real (errors (A t) ε)|}
  have bm : MeasurableSet B := by
    change MeasurableSet {x | ∃ t, _}
    rw [setOf_exists]
    exact MeasurableSet.iUnion fun t => measurableSet_lt measurable_const ((empirical_measurable (A t) ε).sub_const _).abs
  let val := fun (x : Fin N → Report n m) => peak (fun s => ∑ i, centered μ A ε s (x i))
  have vi : Integrable val P := by
    apply integrable_peak
    · intro s; exact Finset.measurable_sum _ (fun i _ => (centered_measurable μ A ε s).comp (measurable_pi_apply i))
    · intro s; exact integrable_finset_sum _ (fun i _ =>
        ((iid_coordinate μ i).integrable_comp (centered_measurable μ A ε s).aestronglyMeasurable).2 (centered_integrable μ A ε s))
  have bound (x) : B.indicator (fun _ => (N:ℝ)*γ) x ≤ val x := by
    by_cases hx : x∈B
    · rw [indicator_of_mem hx]
      obtain ⟨t,ht⟩ := hx
      exact (mul_le_mul_of_nonneg_left ht.le (by positivity)).trans (observed_deviation_le hn μ A ε x t)
    · rw [indicator_of_not_mem hx]
      exact (mul_nonneg (Nat.cast_nonneg N) (abs_nonneg _)).trans (observed_deviation_le hn μ A ε x (Classical.arbitrary T))
  have integ := (integral_mono ((integrable_const _).indicator bm) vi bound).trans (peak_le_cost μ A ε hg hN)
  rw [integral_indicator_const _ bm,smul_eq_mul] at integ
  have pos : 0<(N:ℝ)*γ := mul_pos (by positivity) hg
  have b : P.real B ≤ 1/2 := by
    apply (mul_le_mul_iff_of_pos_right pos).mp
    linarith only [integ]
  exact (ENNReal.ofReal_toReal (measure_ne_top P B)) ▸ ENNReal.ofReal_le_ofReal b

end
end GameUniqueness.EquilibriumCertificates.ReportLottery
