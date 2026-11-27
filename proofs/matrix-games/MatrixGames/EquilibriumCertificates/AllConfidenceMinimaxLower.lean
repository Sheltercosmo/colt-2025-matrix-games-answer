import MatrixGames.EquilibriumCertificates.MinimaxConfidenceThinning
import MatrixGames.EquilibriumCertificates.RareSuccessMinimaxLower
import MatrixGames.EquilibriumCertificates.AllConfidenceDiscovery

/-! # Discovery and statistical lower bounds at all confidence levels -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]

private theorem weak_coverage {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε)
    (large : 1/10<δ) (hd' : δ<1) :
    ENNReal.ofReal (1-δ)*(n*m:ℕ) ≤ 256*minimax n m c ε δ := by
  have nn := Fin.nontrivial_iff_two_le.mp (inferInstance : Nontrivial (Fin n))
  have mm := Fin.nontrivial_iff_two_le.mp (inferInstance : Nontrivial (Fin m))
  have ap := sub_pos.mpr hd'
  by_cases thin : min n m≤2
  · have dim : n*m ≤ 256*max (n/2) (m/2) := by
      rw [min_le_iff] at thin
      rcases thin with h|h
      · have hn : n=2 := by omega
        rw [hn]
        have z := Nat.le_max_right (2/2) (m/2)
        omega
      · have hm : m=2 := by omega
        rw [hm]
        have z := Nat.le_max_left (n/2) (2/2)
        omega
    let a := ENNReal.ofReal (1-δ)
    have cap := pointwise_ge_paired_action_coverage (fun (_ : Fin n) (_ : Fin m) => (0:ℝ)) c ε δ
    have eq : 1-ENNReal.ofReal δ=a := by dsimp [a]; rw [ENNReal.ofReal_sub 1 (by linarith : 0≤δ),ENNReal.ofReal_one]
    rw [eq] at cap
    have d : ((n*m:ℕ):ℝ≥0∞) ≤ 256*max (↑(n/2:ℕ):ℝ≥0∞) ↑(m/2:ℕ) := by
      rcases le_total (n/2) (m/2) with h|h
      · rw [max_eq_right h] at dim
        rw [max_eq_right (show (↑(n/2:ℕ):ℝ≥0∞)≤↑(m/2:ℕ) by exact_mod_cast h)]
        exact_mod_cast dim
      · rw [max_eq_left h] at dim
        rw [max_eq_left (show (↑(m/2:ℕ):ℝ≥0∞)≤↑(n/2:ℕ) by exact_mod_cast h)]
        exact_mod_cast dim
    apply (mul_le_mul_left' d a).trans
    calc a*(256*max (↑(n/2:ℕ):ℝ≥0∞) ↑(m/2:ℕ)) = 256*(max (↑(n/2:ℕ):ℝ≥0∞) ↑(m/2:ℕ)*a) := by ring
         _ ≤ _ := mul_le_mul_left' (cap.trans (pointwise_le_minimax _ c ε δ)) _
  · cases n with
    | zero => omega
    | succ r =>
      cases m with
      | zero => omega
      | succ k =>
        have hr : 2≤r := by omega
        have hk : 2≤k := by omega
        have dim : (r+1)*(k+1) ≤ 16*((r-1)*(k/2)) := calc
          _ ≤ (4*(r-1))*(4*(k/2)) := Nat.mul_le_mul (by omega) (by omega)
          _ = _ := by ring
        unfold minimax
        rw [ENNReal.mul_iInf_of_ne (by norm_num : (256:ℝ≥0∞)≠0) (by norm_num : (256:ℝ≥0∞)≠⊤)]
        apply le_iInf; intro P
        obtain ⟨A,hard,_⟩ := HiddenSearch.weak_separation P.2 hr hk hc he large hd'
        have d : (((r+1)*(k+1):ℕ):ℝ) ≤ 16*((r-1:ℕ):ℝ)*((k/2:ℕ):ℝ) := by
          rw [mul_assoc]; exact_mod_cast dim
        have hreal : (1-δ)*(((r+1)*(k+1):ℕ):ℝ) ≤ 256*((1-δ)*(r-1:ℕ)*(k/2:ℕ)/16) := by
          exact (mul_le_mul_of_nonneg_left d ap.le).trans_eq (by ring)
        calc _ = ENNReal.ofReal ((1-δ)*(((r+1)*(k+1):ℕ):ℝ)) := by rw [ENNReal.ofReal_mul ap.le,ENNReal.ofReal_natCast]
             _ ≤ 256*ENNReal.ofReal ((1-δ)*(r-1:ℕ)*(k/2:ℕ)/16) := by
               simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤256),ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hreal
             _ ≤ _ := mul_le_mul_left' (hard.trans ((le_iSup (fun E : CellLaws A c => expected P.val E) _).trans
               (le_iSup (fun B : Fin (r+1) → Fin (k+1) → ℝ => ⨆ E : CellLaws B c, expected P.val E) A))) _

/-- On unrestricted rectangular matrices the worst common learner must pay
for cell discovery and for statistical discrimination, at every error level. -/
theorem all_confidence_minimax_lower {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε)
    (hd : 0<δ) (hd' : δ<1) :
    allConfidenceBenchmark n m c ε δ ≤
      (4000256+9*ENNReal.ofReal extractionConstant)*minimax n m c ε δ := by
  let D := (c:ℝ)*((n:ℝ)+m)/ε^2
  have dp : 0≤D := by dsimp [D]; positivity
  by_cases small : δ≤1/10
  · have h := (worst_pointwise_and_minimax (n:=n) (m:=m) hc he hd small).2.2
    apply le_trans _ (h.trans (mul_le_mul_right' le_add_self _))
    unfold allConfidenceBenchmark rectangularBenchmark
    apply add_le_add_right
    have a : ENNReal.ofReal (1-δ) ≤ 1 := (ENNReal.ofReal_le_ofReal (by linarith : 1-δ≤1)).trans_eq ENNReal.ofReal_one
    simpa only [one_mul] using mul_le_mul_right' a ((n*m:ℕ):ℝ≥0∞)
  · have cov := weak_coverage (n:=n) (m:=m) hc he (lt_of_not_ge small) hd'
    have low := rare_success_minimax_lower (n:=n) (m:=m) hc he hd.le hd'
    have logBound : log (1/δ) ≤ 10*(1-δ) := by
      have a := Real.log_le_sub_one_of_pos (one_div_pos.mpr hd)
      have b : 1/δ-1=(1-δ)/δ := by field_simp
      have z : 1-δ ≤ (10*(1-δ))*δ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hd'.le) (show 0≤δ-1/10 by linarith)]
      exact a.trans (b.le.trans ((div_le_iff₀ hd).mpr z))
    have lp : 0≤log (1/δ) := log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
    have stat : ENNReal.ofReal (log (1/δ))*ENNReal.ofReal D ≤ 4000000*minimax n m c ε δ := by
      apply le_trans _ (mul_le_mul_left' low 4000000)
      rw [←ENNReal.ofReal_mul lp,←ENNReal.ofReal_ofNat (n:=4000000),←ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_right logBound dp
      exact h.trans_eq (by dsimp [D]; ring)
    apply (add_le_add cov stat).trans
    rw [←add_mul]
    apply mul_le_mul_right'
    exact (by norm_num : (256:ℝ≥0∞)+4000000=4000256).le.trans le_self_add

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
