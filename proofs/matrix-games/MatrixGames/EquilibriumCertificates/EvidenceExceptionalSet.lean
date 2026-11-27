import MatrixGames.EquilibriumCertificates.EvidenceConcentration
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Controlling large coordinate evidence and small joint evidence -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set
open MatrixGames.EquilibriumCertificates
open scoped BigOperators ENNReal
noncomputable section

def evidenceSlope := min (exp (1/50)-1-1/50) (exp (-1/50)-1+1/50)

theorem evidenceSlope_pos : 0 < evidenceSlope := by
  apply lt_min
  · linarith [Real.add_one_lt_exp (by norm_num : (1/50:ℝ) ≠ 0)]
  · linarith [Real.add_one_lt_exp (by norm_num : (-1/50:ℝ) ≠ 0)]

private theorem scaled_loss (y : ℝ) {L : ℝ} (hL : 1≤L) :
    L * (exp y - 1 - y) ≤ likelihoodLoss (exp (y*L)) := by
  have b := one_add_mul_self_le_rpow_one_add (s := exp y-1)
    (by linarith [exp_pos y]) hL
  rw [show 1+(exp y-1) = exp y by ring, Real.rpow_def_of_pos (exp_pos _), log_exp] at b
  simp only [likelihoodLoss,log_exp]
  linarith

private theorem tangent_loss (x y : ℝ) :
    (exp y-1)*(x-y) ≤ likelihoodLoss (exp x)-likelihoodLoss (exp y) := by
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add, add_sub_cancel] at e
  simp only [likelihoodLoss, log_exp]
  linarith

private theorem low_loss {L z : ℝ} (hL : 1≤L) (hz : 0<z) (low : z < exp (-L/50)) :
    evidenceSlope * L ≤ likelihoodLoss z := by
  have v : evidenceSlope ≤ exp (-1/50)-1-(-1/50) := by dsimp [evidenceSlope]; linarith [min_le_right (exp (1/50)-1-1/50) (exp (-1/50)-1+1/50)]
  have x := log_lt_log hz low
  rw [log_exp] at x
  have y : -1/50*L ≤ 0 := by linarith
  have p := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr y))
    (show log z-(-1/50*L) ≤ 0 by linarith)
  have t := tangent_loss (log z) (-1/50*L)
  rw [exp_log hz] at t
  linarith [scaled_loss (-1/50) hL,mul_le_mul_of_nonneg_right v (by linarith : 0≤L)]

private theorem high_loss {L z : ℝ} (hL : 1≤L) (hz : 0<z) (high : exp (L/50) < z) :
    evidenceSlope * L ≤ likelihoodLoss z := by
  have v : evidenceSlope ≤ exp (1/50)-1-1/50 := min_le_left _ _
  have x := log_lt_log (exp_pos _) high
  rw [log_exp] at x
  have y : 0 ≤ 1/50*L := by linarith
  have p := mul_nonneg (sub_nonneg.mpr (one_le_exp y)) (show 0 ≤ log z-(1/50*L) by linarith)
  have t := tangent_loss (log z) (1/50*L)
  rw [exp_log hz] at t
  linarith [scaled_loss (1/50) hL,mul_le_mul_of_nonneg_right v (by linarith : 0≤L)]

variable {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With a single exceptional set over all channels, the combination of the
product and coordinate loss costs at most seven queries divided by scale. -/
theorem rare_evidence_records (P : Rule n m) (A : Fin n → Fin m → ℝ) (ch : Cell n m → ι)
    {h L : ℝ} (hh : 0<h) (hL : 1≤L) (t : ℕ) :
    let M := channelEvidenceAt P A ch h t
    evidenceSlope*L*(law (gaussianCells A)).real
      {ω | (∏ i, M i ω) < exp (-L/50) ∨ ∃ i, exp (L/50) < M i ω} ≤ 7*(t:ℝ)/h := by
  classical
  let μ := law (gaussianCells A)
  let M := channelEvidenceAt P A ch h t
  let prod (ω : Tape n m) := ∏ i, M i ω
  let loss (ω : Tape n m) := likelihoodLoss (prod ω) + ∑ i, likelihoodLoss (M i ω)
  have p i (ω : Tape n m) : 0 < M i ω := spikeSlab_pos _ hh _ _
  have pp (ω) : 0 < prod ω := Finset.prod_pos fun i _ => p i ω
  have meas i := measurable_channelEvidenceAt P A ch hh i t
  have integ (f : Tape n m → ℝ) (mf : Measurable f) (a : ℝ) (ha : 0<a) (lo : ∀ ω, a ≤ f ω)
      (norm : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ)=1) : Integrable (fun ω => likelihoodLoss (f ω)) μ := by
    have H := integrals_of_evidence f mf a ha lo norm
    exact (H.1.sub (integrable_const _)).sub H.2.2
  have locali i := integ (M i) (meas i) (1/2) (by norm_num) (fun _ => evidence_half hh _ _)
    (channel_lintegral_one P A ch hh i t)
  have pm : Measurable prod := Finset.measurable_prod _ (fun i _ => meas i)
  have lo (ω) : (1/2:ℝ)^(Fintype.card ι) ≤ prod ω := by
    simpa only [Finset.prod_const,Finset.card_univ] using Finset.prod_le_prod
      (s:=Finset.univ) (f:=fun _ : ι => (1/2:ℝ)) (g:=fun i => M i ω)
      (fun _ _ => by norm_num) (fun i _ => evidence_half hh _ _)
  have joint := integ prod pm _ (by positivity) lo (product_lintegral_one P A ch hh t)
  have si := integrable_finset_sum (s:=Finset.univ) (fun i _ => locali i)
  have nn (ω) : 0 ≤ loss ω := add_nonneg (likelihoodLoss_nonneg (pp ω))
    (Finset.sum_nonneg fun i _ => likelihoodLoss_nonneg (p i ω))
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ nn) (joint.add si) (evidenceSlope*L)
  let B := {ω | prod ω < exp (-L/50) ∨ ∃ i, exp (L/50)<M i ω}
  have sub : B ⊆ {ω | evidenceSlope*L ≤ loss ω} := by
    intro ω bad
    rcases bad with b|⟨i,b⟩
    · exact (low_loss hL (pp ω) b).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => likelihoodLoss_nonneg (p j ω)))
    · refine (high_loss hL (p i ω) b).trans ?_
      exact (Finset.single_le_sum (fun j _ => likelihoodLoss_nonneg (p j ω)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (likelihoodLoss_nonneg (pp ω)))
  have q := fixed_record_entropy P A ch hh t
  change (∫ ω,likelihoodLoss (prod ω) ∂μ) = _ ∧ _ ≤ _ at q
  change evidenceSlope*L*μ.real B ≤ _
  refine (mul_le_mul_of_nonneg_left (measureReal_mono sub (measure_ne_top _ _))
    (mul_nonneg evidenceSlope_pos.le (by linarith))).trans (mark.trans ?_)
  change (∫ ω, likelihoodLoss (prod ω) + ∑ i, likelihoodLoss (M i ω) ∂μ) ≤ _
  rw [integral_add joint si,integral_finset_sum _ (fun i _ => locali i)]
  have eq := q.1
  have ub := q.2
  change (∫ ω, likelihoodLoss (prod ω) ∂μ) ≤ 7*(t:ℝ)/(2*h) at ub
  change (∫ ω, likelihoodLoss (prod ω) ∂μ) = (∑ i, ∫ ω, likelihoodLoss (M i ω) ∂μ) at eq
  rw [← eq]
  linarith [show 7*(t:ℝ)/(2*h)+7*(t:ℝ)/(2*h) = 7*(t:ℝ)/h by ring]
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
