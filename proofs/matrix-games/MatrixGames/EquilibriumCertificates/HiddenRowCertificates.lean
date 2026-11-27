import MatrixGames.EquilibriumCertificates.AnchoredCertificateCost

/-! # Named certificates for the hidden-row matrices -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch
open MeasureTheory Real Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {r k : ℕ}

private theorem mix_base (M : Marks r k) (i : Fin r) (t g B H : ℝ) :
    baseline (matrix M (some i) g B H) (mixture i t) anchor = -t*g := by
  unfold baseline
  simp_rw [row_anchor]
  rw [Fin.sum_univ_succ]
  simp [matrix,mixture,ite_mul]

/-- The slack divided by the mass of the corresponding deviation is at
least the gap parameter throughout the named certificate. -/
theorem normalized_slacks (M : Marks r k) (i : Fin r) {ε t g B H : ℝ}
    (ht : 0≤t) (hg : 0<g) (et : 2*t*g≤ε) (large : 2*g≤t*B) :
    (∀ a, g*(1-mixture i t a) ≤ rowSlack (matrix M (some i) g B H) ε (mixture i t) anchor a) ∧
    (∀ j, g*(1-anchor j) ≤ colSlack (matrix M (some i) g B H) ε (mixture i t) anchor j) := by
  have tg := mul_nonneg ht hg.le
  constructor
  · intro a
    rw [rowSlack,mix_base,row_anchor]
    refine Fin.cases (by simp [mixture,matrix]; nlinarith) (fun v => ?_) a
    simp [matrix,mixture]; split_ifs <;> nlinarith
  · intro j
    rw [colSlack,mix_base,mixture_column]
    refine Fin.cases (by simp [matrix,anchor]; nlinarith) (fun v => ?_) j
    simp [anchor,matrix]
    nlinarith

def witness (M : Marks r k) (i : Fin r) {ε t g B H : ℝ}
    (ht : 0≤t) (ht1 : t≤1) (hg : 0<g) (et : 2*t*g≤ε) (large : 2*g≤t*B) :
    StrictAnswer (matrix M (some i) g B H) ε where
  p := mixture i t
  q := anchor
  rowStrategy := mixture_strategy i ht ht1
  colStrategy := anchor_strategy
  rowStrict a h := (mul_pos hg (sub_pos.mpr h)).trans_le ((normalized_slacks M i ht hg et large).1 a)
  colStrict j h := (mul_pos hg (sub_pos.mpr h)).trans_le ((normalized_slacks M i ht hg et large).2 j)


theorem named_cost (M : Marks r k) (i : Fin r) {c : ℝ≥0} {ε δ t g B H : ℝ}
    (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10)
    (ht : 0≤t) (ht1 : t≤1) (hg : 0<g) (et : 2*t*g≤ε) (large : 2*g≤t*B)
    (calibrated : (c:ℝ)*log (1/δ) ≤ g^2) :
    pointwise (matrix M (some i) g B H) c ε δ ≤ ENNReal.ofReal (82944*((r:ℝ)+k+2)) := by
  exact anchored_named_cost _ i hc he hd small ht ht1 hg
    (normalized_slacks M i ht hg et large) calibrated

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch

