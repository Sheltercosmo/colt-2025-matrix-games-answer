import MatrixGames.EquilibriumCertificates.HiddenRowMatrices

/-! # The cost of a two-row, one-column certificate -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch
open MeasureTheory Real Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {r k : ℕ}

private theorem summand {g p s : ℝ} (hg : 0<g) (hs : g*(1-p)≤s) :
    (if p<1 then (1-p)^2/s^2 else 0) ≤ 1/g^2 := by
  split_ifs with h
  · have pos := mul_pos hg (sub_pos.mpr h)
    apply (div_le_div_iff₀ (sq_pos_of_pos (pos.trans_le hs)) (sq_pos_of_pos hg)).mpr
    nlinarith [sq_le_sq' (by linarith : -s≤g*(1-p)) hs]
  · positivity

theorem anchored_named_cost (A : Board (r+1) (k+1)) (i : Fin r) {c : ℝ≥0} {ε δ t g : ℝ}
    (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) (ht : 0≤t) (ht1 : t≤1) (hg : 0<g)
    (sl : (∀ a, g*(1-mixture i t a) ≤ rowSlack A ε (mixture i t) anchor a) ∧
      (∀ j, g*(1-anchor j) ≤ colSlack A ε (mixture i t) anchor j))
    (calibrated : (c:ℝ)*log (1/δ) ≤ g^2) :
    pointwise A c ε δ ≤ ENNReal.ofReal (82944*((r:ℝ)+k+2)) := by
  classical
  let x : StrictAnswer A ε := ⟨mixture i t,anchor,mixture_strategy i ht ht1,anchor_strategy,
    fun a h => (mul_pos hg (sub_pos.mpr h)).trans_le (sl.1 a),
    fun j h => (mul_pos hg (sub_pos.mpr h)).trans_le (sl.2 j)⟩
  have row a := summand hg (sl.1 a)
  have col j := summand hg (sl.2 j)
  have pm : support x.p ⊆ {0,i.succ} := by
    intro a h
    have ha : mixture i t a ≠ 0 := ne_of_gt ((Finset.mem_filter.mp h).2)
    revert ha
    refine Fin.cases (by simp) (fun v hh => ?_) a
    by_cases eq : v=i
    · subst v; simp
    · simp [mixture,eq] at hh
  have qm : support x.q ⊆ {0} := by
    intro j h
    have hj : anchor j ≠ 0 := ne_of_gt ((Finset.mem_filter.mp h).2)
    by_contra no
    exact hj (if_neg (by simpa using no))
  have ff : footprint x ≤ 2*(k+1)+(r+1) := by
    have pp : (support x.p).card ≤ 2 := (Finset.card_le_card pm).trans (Finset.card_insert_le _ _ |>.trans_eq (by simp))
    have qq : (support x.q).card ≤ 1 := (Finset.card_le_card qm).trans_eq (by simp)
    unfold footprint cellCount
    simp only [Fintype.card_fin]
    apply Nat.add_le_add ((Nat.mul_le_mul_left _ pp).trans_eq (Nat.mul_comm ..))
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _) |>.trans (Nat.mul_le_mul_left _ qq)).trans_eq (Nat.mul_one _)
  have ss : (∑ a, if x.p a<1 then (1-x.p a)^2/(rowSlack A ε x.p x.q a)^2 else 0) +
      (∑ j, if x.q j<1 then (1-x.q j)^2/(colSlack A ε x.p x.q j)^2 else 0) ≤
        ((r:ℝ)+k+2)/g^2 := by
    apply (add_le_add (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => row a))
      (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => col j))).trans_eq
    simp; ring
  have nn : 0≤log (1/δ) := log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have prec : ENNReal.ofReal (log (1/δ))*precision (sqrt c) x ≤ ENNReal.ofReal ((r:ℝ)+k+2) := by
    rw [precision,Real.sq_sqrt c.coe_nonneg,←ENNReal.ofReal_mul nn]
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ss c.coe_nonneg) nn).trans
    have z := mul_le_mul_of_nonneg_right calibrated (show 0≤((r:ℝ)+k+2)/g^2 by positivity)
    calc
      _ = ((c:ℝ)*log (1/δ))*(((r:ℝ)+k+2)/g^2) := by ring
      _ ≤ _ := z
      _ = _ := by field_simp
  have footprint_le : (footprint x:ℝ≥0∞) ≤ ENNReal.ofReal (2*((r:ℝ)+k+2)) := by
    rw [show (footprint x:ℝ≥0∞)=ENNReal.ofReal (footprint x:ℝ) by simp]
    apply ENNReal.ofReal_le_ofReal
    have cf : (footprint x:ℝ) ≤ 2*((k:ℝ)+1)+((r:ℝ)+1) := by exact_mod_cast ff
    linarith [Nat.cast_nonneg (α:=ℝ) r]
  have bound := (pointwise_envelope_upper A hc he hd small).trans (mul_le_mul_left'
    (iInf_le (fun y : StrictAnswer A ε => (footprint y:ℝ≥0∞)+ENNReal.ofReal (log (1/δ))*precision (sqrt c) y) x)
    (27648:ℝ≥0∞))
  apply bound.trans ((mul_le_mul_left' (add_le_add footprint_le prec) _).trans_eq ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),
    show (27648:ℝ≥0∞)=ENNReal.ofReal (27648:ℝ) by simp,←ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch

