import MatrixGames.EquilibriumCertificates.RoundedContrastDesign
import MatrixGames.EquilibriumCertificates.RandomStartContrast

/-! # Calibrating a finite assertion at its named matrix

For a single signed contrast, the integer block used by the serialized rule
has the prescribed mean for every board and its anytime type-I error is at
most the requested level. -/
namespace GameUniqueness.EquilibriumCertificates.BlockContrast
open AdaptiveExperiment RandomStartContrast SequentialContrast Real
open scoped ENNReal BigOperators NNReal
noncomputable section
variable {n m : ℕ}

theorem calibrated_assertion (a : Cell n m → ℝ) (ha : 0 < totalWeight a)
    (A : Fin n → Fin m → ℝ) {c : ℝ≥0} (hc : 0<c) {d δ : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ T : Test n m,
      T.center = target T.design A ∧ T.tolerance = d ∧
      (∀ B, target T.design B = ∑ i : Cell n m, a i * B i.1 i.2) ∧
      0 < proxy T.design c ∧ ratio T.tolerance (proxy T.design c) < 1 ∧
      testError T c ≤ ENNReal.ofReal δ ∧
      (T.length:ℝ) ≤ 18*(c:ℝ)*(totalWeight a)^2*log (8/δ)/d^2 +
        ((Finset.univ.filter (fun i => a i ≠ 0)).card:ℝ) := by
  classical
  have hlog : 0 < log (8/δ) := Real.log_pos ((lt_div_iff₀ hδ).mpr (by linarith))
  let t := 18*(c:ℝ)*(totalWeight a)^2*log (8/δ)/d^2
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    simp [totalWeight,h] at ha
  let slot : Slot a t := ⟨i,⟨0,copies_positive a ht ha hi⟩⟩
  haveI : Nonempty (Slot a t) := ⟨slot⟩
  let P := roundedDesign a t
  let T : Test n m := ⟨_,Fintype.card_pos,P,target P A,d,hd⟩
  have hv : 0 < proxy P c := by
    let u := (Fintype.equivFin (Slot a t)) slot
    have hwt : P.weight u = a i / (copies a t i : ℝ) := by
      simp [P,u,roundedDesign,slot]
    have wn : P.weight u ≠ 0 := hwt ▸ div_ne_zero hi
      (Nat.cast_pos.mpr (copies_positive a ht ha hi)).ne'
    have pp : 0 < sqNN (P.weight u)*c := mul_pos (by exact_mod_cast sq_pos_of_ne_zero wn) hc
    exact pp.trans_le (Finset.single_le_sum (fun j _ => zero_le (sqNN (P.weight j)*c)) (Finset.mem_univ u))
  have vb := rounded_proxy a ht ha c
  have vb' : (proxy P c:ℝ) * (18*log (8/δ)) ≤ d^2 := by
    have den : 18*log (8/δ) ≠ 0 := by positivity
    have alg : (c:ℝ)*(totalWeight a)^2/t = d^2/(18*log (8/δ)) := by
      dsimp [t]; field_simp; ring
    rw [alg] at vb
    exact (le_div_iff₀ (by positivity)).mp vb
  have vpos : (0:ℝ) < proxy P c := by exact_mod_cast hv
  have rr : ratio d (proxy P c) ≤ δ/8 := by
    unfold ratio
    calc
      _ ≤ exp (-log (8/δ)) := by
        apply Real.exp_le_exp.mpr
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have rlt : ratio d (proxy P c) < 1 := by linarith
  refine ⟨T,rfl,rfl,rounded_target a ht ha,hv,rlt,?_,rounded_query_count a ht ha⟩
  apply ENNReal.ofReal_le_ofReal
  change 2*ratio d (proxy P c)/(1-ratio d (proxy P c)) ≤ δ
  apply (div_le_iff₀ (sub_pos.mpr rlt)).mpr
  have rp : 0 ≤ ratio d (proxy P c) := (Real.exp_pos _).le
  nlinarith [mul_nonneg (sub_nonneg.mpr hδ') rp]

end
end GameUniqueness.EquilibriumCertificates.BlockContrast
