import MatrixGames.EquilibriumCertificates.DualObservationExperiment
import MatrixGames.EquilibriumCertificates.ExtractionCalibration
import MatrixGames.EquilibriumCertificates.RowExtraction
import MatrixGames.EquilibriumCertificates.RandomBoardCertificates

/-! # The pointwise adaptive lower bound for unit noise -/

open MeasureTheory Real
open scoped BigOperators ENNReal NNReal
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
noncomputable section
variable {n m : ℕ}

def extractionConstant : ℝ := 10000 + 2*massFactor

theorem extractionConstant_pos : 0 < extractionConstant := by
  unfold extractionConstant; linarith [massFactor_pos]

/-- The contribution from even one admissible report bounds the infimum
defining the instance certificate. -/
private theorem envelope_le_extracted (A : Fin n → Fin m → ℝ) (ε : ℝ) {L T : ℝ}
    (hL : 0<L) (hT : 0≤T) (x : StrictAnswer A ε) (K : footprint x < ⌈10000*T⌉₊)
    (H : precision 1 x ≤ ENNReal.ofReal (2*(massFactor*T/L))) :
    certificateEnvelope A ε 1 (ENNReal.ofReal L) ≤ ENNReal.ofReal extractionConstant * ENNReal.ofReal T := by
  have fk : (footprint x:ℝ) < 10000*T := Nat.lt_ceil.mp K
  have kk := ENNReal.ofReal_le_ofReal fk.le
  rw [ENNReal.ofReal_natCast] at kk
  calc
    _ ≤ (footprint x:ℝ≥0∞) + ENNReal.ofReal L * precision 1 x := iInf_le _ x
    _ ≤ ENNReal.ofReal (10000*T) + ENNReal.ofReal L * ENNReal.ofReal (2*(massFactor*T/L)) :=
      add_le_add kk (mul_le_mul_left' H _)
    _ = _ := by
      have hm := massFactor_pos
      rw [←ENNReal.ofReal_mul hL.le, ←ENNReal.ofReal_add (by positivity) (by positivity),
        ←ENNReal.ofReal_mul extractionConstant_pos.le]
      congr 1; unfold extractionConstant; field_simp; ring

/-- A small-footprint candidate is obtained directly from the first stopping
record after excluding the two heavy-side events at the same Gaussian budget. -/
private theorem finite_rule_envelope [Nontrivial (Fin n)] [Nontrivial (Fin m)]
    (P : Rule n m) (A : Fin n → Fin m → ℝ) {ε δ T : ℝ}
    (hc : globallyCorrect P 1 ε δ) (hε : 0<ε) (hδ : 0<δ) (hmax : δ≤1/10)
    (hT0 : 0≤T) (hT : expected P (gaussianCells A) ≤ ENNReal.ofReal T)
    (rows : ¬47/200 < (law (gaussianCells A)).real (returnedBy P ⌈200*T⌉₊ (fun x =>
      robustReport A ε (extractionScale T δ) ⌈10000*T⌉₊ x ∧ massFactor*T/log (1/δ) < rowMarginMass A ε x)))
    (columns : ¬47/200 < (law (gaussianCells (dual A))).real (returnedBy (dualRule P) ⌈200*T⌉₊ (fun x =>
      robustReport (dual A) ε (extractionScale T δ) ⌈10000*T⌉₊ x ∧
        massFactor*T/log (1/δ) < rowMarginMass (dual A) ε x))) :
    certificateEnvelope A ε 1 (ENNReal.ofReal (log (1/δ))) ≤ ENNReal.ofReal extractionConstant*ENNReal.ofReal T := by
  have h1 := (gaussian_budget_dimensions hc hε hδ.le hmax hT0 hT).1
  have hL := log_pos ((one_lt_div hδ).mpr (by linarith : δ<1))
  have hs : 0 < extractionScale T δ := sqrt_pos.mpr (div_pos hL (by linarith))
  have e := affordable_or_heavy_side P A ε hs ⌈10000*T⌉₊ ⌈200*T⌉₊ (massFactor*T/log (1/δ))
    _ (explicit_robust_report A hc hε hδ hmax hT0 hT)
  rcases e with ⟨x,xk,xh⟩|rr|cc
  · exact envelope_le_extracted A ε hL hT0 x xk xh
  · exact False.elim (rows rr)
  · rw [dual_heavy_report] at columns; exact False.elim (columns cc)

/-- Conversion of finite pointwise Gaussian experiments to the operational
infimum over all globally correct procedures. Infinite expected costs are
handled in the extended nonnegative reals. -/
private theorem operational_lower_from_finite (A : Fin n → Fin m → ℝ) {ε δ : ℝ}
    (finite : ∀ P : Rule n m, globallyCorrect P 1 ε δ → ∀ T : ℝ, 0≤T →
      expected P (gaussianCells A) ≤ ENNReal.ofReal T →
      certificateEnvelope A ε 1 (ENNReal.ofReal (log (1/δ))) ≤
        ENNReal.ofReal extractionConstant*ENNReal.ofReal T) :
    certificateEnvelope A ε 1 (ENNReal.ofReal (log (1/δ))) ≤
      ENNReal.ofReal extractionConstant*pointwise A 1 ε δ := by
  let C := ENNReal.ofReal extractionConstant
  have pos : 0<C := ENNReal.ofReal_pos.mpr extractionConstant_pos
  change _ ≤ C*(⨅ P : {P : Rule n m // globallyCorrect P 1 ε δ}, ⨆ E : CellLaws A 1, expected P.1 E)
  rw [ENNReal.mul_iInf_of_ne pos.ne' ENNReal.ofReal_ne_top]
  apply le_iInf; intro P
  refine le_trans ?_ (mul_le_mul_left' (le_iSup (fun E : CellLaws A 1 => expected P.1 E) (gaussianCells A)) C)
  let count := expected P.1 (gaussianCells A)
  by_cases top : count=⊤
  · change _ ≤ C*count; rw [top, ENNReal.mul_top pos.ne']; exact le_top
  · have eq := ENNReal.ofReal_toReal top
    apply le_trans (finite P.val P.property count.toReal ENNReal.toReal_nonneg (by rw [eq]))
    rw [eq]

/-- The named-candidate geometric envelope is a lower bound, up to a universal
constant, for every data-dependent globally correct adaptive procedure. -/
theorem unit_certificate_lower [Nontrivial (Fin n)] [Nontrivial (Fin m)] [NeZero n] [NeZero m]
    (A : Fin n → Fin m → ℝ) {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) (small : δ≤1/10) :
    certificateEnvelope A ε 1 (ENNReal.ofReal (log (1/δ))) ≤
      ENNReal.ofReal extractionConstant * pointwise A 1 ε δ := by
  apply operational_lower_from_finite; intro P correct T ht budget
  apply finite_rule_envelope P A correct hε hδ small ht budget
  · exact no_expensive_row_report P A correct hε hδ small ht budget
  · apply no_expensive_row_report (dualRule P) (dual A) (dual_correct correct) hε hδ small ht
    rwa [dual_gaussian_expected]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
