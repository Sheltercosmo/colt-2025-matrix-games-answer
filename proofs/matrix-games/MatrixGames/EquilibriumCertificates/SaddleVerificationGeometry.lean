import MatrixGames.EquilibriumCertificates.UnilateralDesign
import MatrixGames.EquilibriumCertificates.RandomBoardCertificates

/-! # Fixed-answer Gaussian designs at an exact saddle

A large set of tied pure responses gives a lower bound without a delocalization
hypothesis on either player's weights. On a square iid board, the near-optimal
energy theorem gives a matching order simultaneously for all exact saddles. -/

namespace GameUniqueness.EquilibriumCertificates
open scoped BigOperators ENNReal Topology
open Real Filter MeasureTheory Residual ActualSupport ActualDeletion

private theorem active_precision {I : Type*} [Fintype I] (w s : I → ℝ)
    (hw : IsStrategy w) (J : Finset I) {ε : ℝ} (hJ : ∀ i ∈ J, s i = ε) :
    ((J.card:ℝ)-2)/ε^2 ≤ ∑ i, if w i < 1 then (1-w i)^2/(s i)^2 else 0 := by
  classical
  have bound i : w i ≤ 1 := hw.2 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have mass : (∑ i ∈ J, w i) ≤ 1 := hw.2 ▸ Finset.sum_le_univ_sum_of_nonneg (fun i => hw.1 i)
  have localbound (i) (_hi : i ∈ J) : 1-2*w i ≤ (1-w i)^2 := by nlinarith [sq_nonneg (w i)]
  have H := Finset.sum_le_sum localbound
  rw [Finset.sum_sub_distrib,Finset.sum_const, ← Finset.mul_sum] at H
  simp only [nsmul_eq_mul,mul_one] at H
  have onJ (i) (hi : i ∈ J) : (1-w i)^2/ε^2 =
      (if w i < 1 then (1-w i)^2/(s i)^2 else 0) := by
    rw [hJ i hi]
    by_cases e : w i < 1
    · rw [if_pos e]
    · rw [if_neg e, le_antisymm (bound i) (not_lt.mp e)]
      simp
  calc
    _ ≤ (∑ i ∈ J, (1-w i)^2) / ε^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := Finset.sum_div ..
    _ = _ := Finset.sum_congr rfl onJ
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun i => by split <;> positivity)

/-- If `r` rows and `s` columns meet the saddle value, the inverse design
information lies between the displayed finite-dimensional bounds. -/
theorem saddle_fixed_design {R C : Type*} [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
    [DecidableEq R] [DecidableEq C] {A : R → C → ℝ} {ε v : ℝ} (he : 0 < ε) (η : ℝ)
    (x : StrictAnswer A ε) (hp : RowOptimalAt A v x.p) (hq : ColOptimalAt A v x.q)
    (J : Finset R) (U : Finset C) (hr : ∀ i ∈ J, rowPay A x.q i = v)
    (hc : ∀ j ∈ U, colPay A x.p j = v) :
    ENNReal.ofReal (η^2*((J.card:ℝ)+U.card-4)/ε^2) ≤ fixedDesignTime η x ∧
    fixedDesignTime η x ≤ 8*ENNReal.ofReal (η^2*((Fintype.card R:ℝ)+Fintype.card C)/ε^2) := by
  have hbase := saddle_baseline hp hq
  have r := active_precision (ε := ε) x.p (rowSlack A ε x.p x.q) x.rowStrategy J
    (fun i hi => by simp [rowSlack,hbase, hr i hi])
  have c := active_precision (ε := ε) x.q (colSlack A ε x.p x.q) x.colStrategy U
    (fun j hj => by simp [colSlack,hbase,hc j hj])
  constructor
  · refine le_trans (b := precision η x) (ENNReal.ofReal_le_ofReal ?_) (precision_le_fixedDesignTime _ _)
    calc
      _ = η^2 * (((J.card:ℝ)-2)/ε^2 + ((U.card:ℝ)-2)/ε^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add r c) (sq_nonneg η)
  · exact (fixedDesignTime_le_eight_precision η x).trans
      (mul_le_mul_left' (saddle_cost_bounds he η x hp hq).2 _)

/-- Uniform verification geometry on the original square random board. The bad
event ranges over all exact saddles, including all choices in a tied game. -/
theorem random_board_fixed_design (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (σ : ℝ) (hσ : 0 < σ)
    (var : (∫ x : ℝ, x^2 ∂μ) = σ^2) (ε : ℕ → ℝ) (η : ℝ)
    (he : ∀ n, 0 < ε n) (rate : Tendsto (fun N : ℕ => ε N * sqrt N) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real {z |
      ∃ (x : StrictAnswer (readBoard z) (ε (n+1))) (v : ℝ),
        RowOptimalAt (readBoard z) v x.p ∧ ColOptimalAt (readBoard z) v x.q ∧
        ¬(ENNReal.ofReal (η^2*(n+1:ℕ)/(32*(ε (n+1))^2)) ≤ fixedDesignTime η x ∧
          fixedDesignTime η x ≤ 8*ENNReal.ofReal (η^2*((n+1:ℕ)+(n+1:ℕ))/(ε (n+1))^2))})
      atTop (𝓝 0) := by
  have H := random_board_certificate_lower μ sym h₂ σ hσ var ε η he rate
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ H
  apply Eventually.of_forall
  intro n
  letI : IsProbabilityMeasure (law μ (n+1) (n+1)) := by unfold law; infer_instance
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro z ⟨x,v,hp,hq,bad⟩
  refine ⟨x,fun H => bad ⟨?_,?_⟩⟩
  · exact ((ENNReal.ofReal_le_ofReal H.2).trans ENNReal.ofReal_toReal_le).trans
      (precision_le_fixedDesignTime η x)
  · simpa using (fixedDesignTime_le_eight_precision η x).trans
      (mul_le_mul_left' (saddle_cost_bounds (he _) η x hp hq).2 8)

end GameUniqueness.EquilibriumCertificates
