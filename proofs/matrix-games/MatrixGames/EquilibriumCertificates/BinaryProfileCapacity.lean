import MatrixGames.EquilibriumCertificates.BinaryQuarticProfile
import MatrixGames.EquilibriumCertificates.BinaryMixedGeometry

/-! # Growth of the reciprocal local success profile -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Set Real
noncomputable section

def boardRoot (A : Board) (ε α : ℝ) := let h := interaction A
  quarticRoot |h| (edge (anchor h (pNum A))) (edge (anchor h (qNum A))) ε α

def capacity (A : Board) (ε r : ℝ) := let h := interaction A
  max 1 (r*anchoredWidth h (pNum A) r/ε)*max 1 (r*anchoredWidth h (qNum A) r/ε)

theorem capacity_one (A : Board) (ε r : ℝ) : 1≤capacity A ε r :=
  one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..)

theorem boardRoot_pos (A : Board) {ε α : ℝ} (he : 0<ε) (ha : 0<α) : 0<boardRoot A ε α :=
  quarticRoot_pos he ha

private theorem edge_unit {x : ℝ} (hx : x∈Icc 0 1) : edge x∈Icc (0:ℝ) 1 :=
  ⟨le_min hx.1 (sub_nonneg.mpr hx.2),(min_le_left _ _).trans hx.2⟩

private theorem reciprocal_factor {ε w : ℝ} (ep : 0<ε) (wp : 0<w) :
    min 1 (ε/w)*max 1 (w/ε)=1 := by
  rcases le_total ε w with h|h
  · rw [min_eq_right ((div_le_one wp).2 h),max_eq_right ((one_le_div ep).2 h)]
    field_simp
  · rw [min_eq_left ((one_le_div wp).2 h),max_eq_left ((div_le_one ep).2 h),mul_one]

theorem cap_at_root (A : Board) {ε α : ℝ} (he : 0<ε) (ha : 0<α) (hl : α<1) :
    α*capacity A ε (boardRoot A ε α)=1 := by
  let h := interaction A; let p := edge (anchor h (pNum A)); let q := edge (anchor h (qNum A))
  let R := boardRoot A ε α
  have hp : p∈Icc (0:ℝ) 1 := edge_unit (anchor_in ..)
  have hq : q∈Icc (0:ℝ) 1 := edge_unit (anchor_in ..)
  have rp : 0<R := boardRoot_pos A he ha
  have shape (v : ℝ) : width |h| (edge (anchor h v)) R = anchoredWidth h v R := by
    by_cases hh : |h|=0
    · rw [width,if_pos hh,anchoredWidth,movement,if_pos hh,max_eq_right (edge_unit (anchor_in ..)).2]
    · simp [width,anchoredWidth,movement,hh]
  let X := R*anchoredWidth h (pNum A) R; let Y := R*anchoredWidth h (qNum A) R
  have xp : 0<X := mul_pos rp ((movement_pos (abs_nonneg h) rp).trans_le (le_max_right _ _))
  have yp : 0<Y := mul_pos rp ((movement_pos (abs_nonneg h) rp).trans_le (le_max_right _ _))
  have g : profile |h| p q ε R=α := profile_at_quarticRoot (abs_nonneg h) hp hq he ha hl
  change α*capacity A ε R=1
  conv_lhs => lhs; rw [←g]
  unfold profile
  dsimp [p,q]; rw [shape,shape]
  change (min 1 (ε/X)*min 1 (ε/Y))*(max 1 (X/ε)*max 1 (Y/ε))=1
  calc _ = (min 1 (ε/X)*max 1 (X/ε))*(min 1 (ε/Y)*max 1 (Y/ε)) := by ring
       _ = 1 := by rw [reciprocal_factor he xp,reciprocal_factor he yp,mul_one]

private theorem weight_mono (h v : ℝ) {r s : ℝ} (rs : r≤s) : anchoredWidth h v r≤anchoredWidth h v s := by
  unfold anchoredWidth movement
  by_cases hz : |h|=0
  · simp [hz]
  · simp only [if_neg hz]; exact max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right rs (abs_nonneg _)))

theorem capacity_growth (A : Board) {ε r s : ℝ} (he : 0<ε) (hr : 0<r) (rs : r≤s)
    (active : 1<capacity A ε r) : s*capacity A ε r ≤ r*capacity A ε s := by
  let h := interaction A
  let term (v t : ℝ) := t*anchoredWidth h v t/ε
  have wn (v : ℝ) : 0≤anchoredWidth h v r := (movement_pos (abs_nonneg h) hr).le.trans (le_max_right _ _)
  have trans1 (v : ℝ) : s*term v r ≤ r*term v s := by
    have e := mul_le_mul_of_nonneg_left (weight_mono h v rs) (show 0≤r*s/ε by exact div_nonneg (mul_nonneg hr.le (hr.le.trans rs)) he.le)
    dsimp [term]; convert e using 1 <;> ring
  have trans2 (v : ℝ) : max 1 (term v r) ≤ max 1 (term v s) := by
    apply max_le_max_left _
    exact div_le_div_of_nonneg_right (mul_le_mul rs (weight_mono h v rs) (wn v) (hr.le.trans rs)) he.le
  have trans3 (v : ℝ) (active : 1<term v r) : s*max 1 (term v r) ≤ r*max 1 (term v s) := by
    rw [max_eq_right active.le]
    exact (trans1 v).trans (mul_le_mul_of_nonneg_left (le_max_right ..) hr.le)
  let p := pNum A; let q := qNum A
  have active_side : 1<term p r ∨ 1<term q r := by
    by_contra! zero
    change 1 < max 1 (term p r)*max 1 (term q r) at active
    rw [max_eq_left zero.1,max_eq_left zero.2,mul_one] at active; exact (lt_irrefl _ active)
  change s*(max 1 (term p r)*max 1 (term q r))≤r*(max 1 (term p s)*max 1 (term q s))
  rcases active_side with ap|aq
  · rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul (trans3 p ap) (trans2 q) (zero_le_one.trans (le_max_left ..)) (mul_nonneg hr.le (zero_le_one.trans (le_max_left ..)))
  · rw [mul_comm (max 1 (term p r)),mul_comm (max 1 (term p s)),←mul_assoc,←mul_assoc]
    exact mul_le_mul (trans3 q aq) (trans2 p) (zero_le_one.trans (le_max_left ..)) (mul_nonneg hr.le (zero_le_one.trans (le_max_left ..)))

end
end GameUniqueness.EquilibriumCertificates.BinaryGame
