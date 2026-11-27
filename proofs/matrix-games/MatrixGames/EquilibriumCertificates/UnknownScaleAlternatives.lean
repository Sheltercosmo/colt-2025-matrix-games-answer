import MatrixGames.EquilibriumCertificates.AdditivePayoffCertificate
import MatrixGames.EquilibriumCertificates.CompetitiveCost

/-! # Additive alternatives at unknown payoff scales -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open Real MeasureTheory
open scoped ENNReal NNReal BigOperators
noncomputable section

def tiltRow (θ : ℝ) (i : Fin 2) := if i=0 then θ else 0
def tiltColumn (j : Fin 2) : ℝ := if j=0 then 0 else 1
def rowTiltBoard (θ : ℝ) := additivePayoff (tiltRow θ) tiltColumn

theorem scale_answers_disjoint {ε θ : ℝ} (he : 0<ε) (ht : 4*ε ≤ θ) (p q : Fin 2 → ℝ) :
    ¬ (Good (rowTiltBoard θ) ε p q ∧ Good (rowTiltBoard (-θ)) ε p q) := by
  rintro ⟨pos,neg⟩
  have a := pos.2.2.1 0
  have b := neg.2.2.1 1
  have ps := pos.1.2
  have qs := pos.2.1.2
  simp only [Fin.sum_univ_two] at ps qs
  have base (v : ℝ) : baseline (rowTiltBoard v) p q = p 0*v + q 1 := by
    simp [baseline,rowPay,rowTiltBoard,additivePayoff,tiltRow,tiltColumn,Fin.sum_univ_two]
    linear_combination p 0*v*qs + q 1*ps
  have row0 (v : ℝ) : rowPay (rowTiltBoard v) q 0 = v+q 1 := by
    simp [rowPay,rowTiltBoard,additivePayoff,tiltRow,tiltColumn,Fin.sum_univ_two]
    linear_combination v*qs
  have row1 (v : ℝ) : rowPay (rowTiltBoard v) q 1=q 1 := by
    simp [rowPay,rowTiltBoard,additivePayoff,tiltRow,tiltColumn,Fin.sum_univ_two]
  rw [base,row0] at a
  rw [base,row1] at b
  linarith

/-- On each positive row tilt its named verification cost is bounded by a
constant times log(1/δ)/θ². -/
theorem scale_pointwise_upper {ε θ δ : ℝ} (he : 0<ε) (ht : 0<θ) (h1 : θ≤1)
    (hd : 0<δ) (small : δ≤1/10) :
    pointwise (rowTiltBoard θ) 1 ε δ ≤ ENNReal.ofReal (138240*log (1/δ)/θ^2) := by
  let L := log (1/δ)
  have oneL : 1≤L := by
    apply (le_log_iff_exp_le (by positivity)).mpr
    apply le_trans (le_of_lt (lt_trans exp_one_lt_d9 (by norm_num : (2.7182818286:ℝ)<3))) _
    exact (le_div_iff₀ hd).mpr (by linarith)
  have gap : additiveGapSum (tiltRow θ) tiltColumn 0 0 ε ≤ 2/θ^2 := by
    rw [additiveGapSum,show (Finset.univ : Finset (Fin 2)).erase 0={1} by decide]
    simp only [Finset.sum_singleton,tiltRow,tiltColumn,if_pos rfl,if_neg (show (1:Fin 2)≠0 by decide),ite_true,
      sub_zero,add_zero]
    have a := one_div_le_one_div_of_le (sq_pos_of_pos ht)
      (pow_le_pow_left₀ ht.le (show θ≤ε+θ by linarith) 2)
    have b := one_div_le_one_div_of_le (sq_pos_of_pos ht)
      (pow_le_pow_left₀ ht.le (show θ≤ε+1 by linarith) 2)
    convert add_le_add a b using 1; ring
  have best i : tiltRow θ i≤tiltRow θ 0 := by fin_cases i <;> simp [tiltRow,ht.le]
  have low j : tiltColumn 0≤tiltColumn j := by fin_cases j <;> simp [tiltColumn]
  have h := (additive_pointwise_bounds (tiltRow θ) tiltColumn 0 0 best low he hd (by norm_num : (0:ℝ≥0)<1) small).2
  change pointwise (rowTiltBoard θ) 1 ε δ ≤ _ at h
  norm_num only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat,NNReal.coe_one,one_mul] at h
  have Lp : 0≤L := by linarith
  have g := ENNReal.ofReal_le_ofReal gap
  change pointwise (rowTiltBoard θ) 1 ε δ ≤ 27648*(3+ENNReal.ofReal L*ENNReal.ofReal _) at h
  apply h.trans
  apply le_trans (mul_le_mul_left' (add_le_add_left (mul_le_mul_left' g _) 3) 27648)
  rw [←ENNReal.ofReal_mul Lp,←ENNReal.ofReal_ofNat 3,←ENNReal.ofReal_add (by norm_num) (by positivity),
    ←ENNReal.ofReal_ofNat 27648,←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have sq : θ^2≤1 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h1)]
  change 27648*(3+L*(2/θ^2))≤138240*L/θ^2
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  field_simp [ht.ne']
  linarith

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

