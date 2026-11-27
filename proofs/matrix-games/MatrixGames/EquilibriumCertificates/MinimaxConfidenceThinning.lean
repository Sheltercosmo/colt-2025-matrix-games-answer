import MatrixGames.EquilibriumCertificates.FiniteAnswerLottery
import MatrixGames.EquilibriumCertificates.MinimaxConfidenceTheorem

/-! # Interpolation between a baseline learner and a zero-observation answer -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real Set
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Any operational minimax procedure can be thinned by an independent coin.
This charges query cost only on the branch which actually runs the procedure. -/
theorem minimax_thinning (ε : ℝ) (c : ℝ≥0) {β δ : ℝ} (hb : 0≤β) (h : β<δ) (hd : δ<1) :
    minimax n m c ε δ ≤ ENNReal.ofReal ((1-δ)/(1-β))*minimax n m c ε β := by
  let r := (1-δ)/(1-β)
  have bp : 0<1-β := by linarith
  have rp : 0<r := div_pos (sub_pos.mpr hd) bp
  have ro : r<1 := (div_lt_one bp).mpr (by linarith)
  let Q : Rule n m := immediateRule (fun _ => (0,0)) measurable_const
  have valid : globallyCorrect Q c ε 1 := by
    intro A E
    refine ⟨Filter.Eventually.of_forall fun _ => ⟨0,rfl⟩,?_⟩
    simpa using (measure_mono (μ:=law E) (subset_univ (error Q A ε)))
  have zero (ω : Tape n m) : count Q ω=0 := by
    simpa using count_eq_firstStop Q ω (T:=0) ⟨rfl,fun j => Fin.elim0 j⟩
  change _ ≤ ENNReal.ofReal r * ⨅ P : {P : Rule n m // globallyCorrect P c ε β}, _
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr rp).ne' ENNReal.ofReal_ne_top]
  apply le_iInf; intro P
  have ok := mixed_global P.2 valid hb zero_le_one rp ro
  have e : r*β+(1-r)*1=δ := by dsimp [r]; field_simp; ring
  rw [e] at ok
  refine (iInf_le _ ⟨_,ok⟩).trans (iSup_le fun A => iSup_le fun E => ?_)
  rw [mixed_expected _ _ rp ro,show expected Q E=0 by simp [expected,zero],mul_zero,add_zero]
  exact mul_le_mul_left' ((le_iSup (fun F : CellLaws A c => expected P.val F) E).trans
    (le_iSup (fun B : Fin n→Fin m→ℝ => ⨆ F : CellLaws B c, expected P.val F) A)) _

/-- Proposed rectangular budget: discovery of cells is paid at the target
success probability, while statistical precision costs logarithmic confidence. -/
def allConfidenceBenchmark (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1-δ)*(n*m:ℕ) + ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)

/-- A dimension-uniform baseline bound at error one tenth propagates to every
confidence level.  The coefficient can also encode a class-specific baseline. -/
theorem minimax_all_confidences_of_baseline [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ) (hd' : δ<1) (B : ℝ≥0∞)
    (baseline : minimax n m c ε (1/10) ≤ B*((n*m:ℕ)+ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2))) :
    minimax n m c ε δ ≤ (2+2*ENNReal.ofReal confidenceEpisodeFactor)*(2*B+1)*
      allConfidenceBenchmark n m c ε δ := by
  let a := ENNReal.ofReal (1-δ)
  let L := ENNReal.ofReal (log (1/δ))
  let D := ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)
  let N : ℝ≥0∞ := (n*m:ℕ)
  let C := ENNReal.ofReal confidenceEpisodeFactor
  change minimax n m c ε δ ≤ (2+2*C)*(2*B+1)*(a*N+L*D)
  by_cases small : δ≤1/10
  · have oneA : 1≤2*a := by
      rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have oneL : 1≤L := by
      rw [←ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
      exact (le_of_lt (show 1<log 10 by rw [←exp_lt_exp,exp_log (by norm_num)]; linarith [exp_one_lt_d9])).trans
        (Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith)))
    have nbound : N ≤ 2*(a*N) := by simpa only [one_mul,mul_assoc] using mul_le_mul_right' oneA N
    have dbound : D ≤ 2*(L*D) := by
      calc D ≤ L*D := by simpa only [one_mul] using mul_le_mul_right' oneL D
           _ ≤ 2*(L*D) := by simpa only [one_mul] using mul_le_mul_right' (by norm_num : (1:ℝ≥0∞)≤2) (L*D)
    have base : minimax n m c ε (1/10) ≤ (2*B)*(a*N+L*D) := baseline.trans <| calc
      B*(N+D) ≤ B*(2*(a*N)+2*(L*D)) := mul_le_mul_left' (add_le_add nbound dbound) B
      _ = _ := by ring
    apply (minimax_confidence_upper (n:=n) (m:=m) hc he hd small).trans
    calc 2*C*(minimax n m c ε (1/10)+L*D) ≤ (2+2*C)*((2*B)*(a*N+L*D) + (a*N+L*D)) :=
           mul_le_mul' le_add_self (add_le_add base le_add_self)
         _ = _ := by ring
  · have thin := minimax_thinning (n:=n) (m:=m) ε c (by norm_num : (0:ℝ)≤1/10) (lt_of_not_ge small) hd'
    have rle : ENNReal.ofReal ((1-δ)/(1-1/10)) ≤ 2*a := by
      rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have pos := sub_nonneg.mpr hd'.le
      norm_num; linarith
    have al : a≤L := by
      apply ENNReal.ofReal_le_ofReal
      rw [one_div,Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos hd]
    apply thin.trans
    calc _ ≤ (2*a)*(B*(N+D)) := mul_le_mul' rle baseline
         _ = 2*B*(a*N+a*D) := by ring
         _ ≤ (2*B+1)*(a*N+L*D) := mul_le_mul' le_self_add (add_le_add_left (mul_le_mul_right' al D) _)
         _ ≤ (2+2*C)*(2*B+1)*(a*N+L*D) := by
           apply mul_le_mul_right'
           simpa only [one_mul] using mul_le_mul_right' (show (1:ℝ≥0∞) ≤ 2+2*C from (by norm_num : (1:ℝ≥0∞)≤2).trans le_self_add) (2*B+1)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
