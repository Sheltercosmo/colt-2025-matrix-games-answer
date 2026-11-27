import MatrixGames.EquilibriumCertificates.HiddenLabelRecovery
import MatrixGames.EquilibriumCertificates.AnchoredCertificateCost

/-! # A label-separated family with inexpensive named certificates -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch.Labeled
open Real Set Function
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {r m k J : ℕ}

/-- For any desired finite label alphabet, the family has disjoint answer
sets conditional on the hidden row. Its named high-confidence cost is
independent of the alphabet size. -/
theorem family (C : PairColumns m k) {ε : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hJ : 0<J) :
    ∃ F : Planting (r+1) (m+1) r k J ε, ∀ M i l,
      pointwise (F.board M i l) c ε (1/10) ≤ ENNReal.ofReal (82944*((r:ℝ)+m+2)) := by
  let w := 8*ε+sqrt ((c:ℝ)*log 10)
  have wp : 0<w := by dsimp [w]; positivity
  have ew : 4*ε≤w := by dsimp [w]; linarith [sqrt_nonneg ((c:ℝ)*log 10)]
  let a := ε/(8*w)
  have ap : 0<a := div_pos he (by positivity)
  have aw : a*w=ε/8 := by dsimp [a]; field_simp; ring
  have jp : 0<(J:ℝ) := by exact_mod_cast hJ
  let t (l : Fin J) := a*(1+(l.val:ℝ)/J)
  have range (l : Fin J) : a≤t l ∧ t l≤2*a := by
    have lo : 0≤(l.val:ℝ)/J := by positivity
    have hi : (l.val:ℝ)/J≤1 := (div_le_one jp).mpr (by exact_mod_cast l.isLt.le)
    dsimp [t]; constructor <;> nlinarith [mul_nonneg ap.le lo,mul_le_mul_of_nonneg_left hi ap.le]
  have tp l : 0<t l := ap.trans_le (range l).1
  have tone l : t l≤1 := (range l).2.trans (by
    dsimp [a]; rw [mul_div_assoc']; apply (div_le_iff₀ (by positivity)).mpr; linarith)
  have tw l : 2*t l*w≤ε := by
    have h := mul_le_mul_of_nonneg_right (range l).2 wp.le
    rw [mul_assoc 2 a w,aw] at h
    rw [mul_assoc 2 (t l) w]
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)).trans (by linarith only [he])
  let g := 100*(J:ℝ)*w
  have gap : 8*w≤g := by
    have j1 : (1:ℝ)≤J := by exact_mod_cast hJ
    dsimp [g]; nlinarith [mul_le_mul_of_nonneg_right j1 wp.le]
  have gp : 0<g := by dsimp [g]; positivity
  let B := 2*g/a
  have bp : 0<B := by dsimp [B]; positivity
  have ab : a*B=2*g := by dsimp [B]; field_simp
  have big l : 2*g≤t l*B := ab ▸ mul_le_mul_of_nonneg_right (range l).1 bp.le
  let H := (k:ℝ)*(B+g)^2/w
  have Hpos : 0≤H := by dsimp [H]; positivity
  have hH : k*(B+g)^2≤H*w := by dsimp [H]; rw [div_mul_cancel₀ _ wp.ne']
  let F : Planting (r+1) (m+1) r k J ε := {
    ref := fun M => board C M none g w B H 0
    board := fun M i l => board C M (some i) g w B H (t l)
    tag := cellTag C
    plant := fun M i l a => locality C M i g w B H (t l) a
    changeMark := fun M i l u v hu a => changeMark C M i u v g w B H (t l) hu a
    labels := by
      intro M i l l' p q hl hl'
      have interv (y : Fin J) := weight_interval (B:=B) (H:=H) C M i he (tp y) (tone y) wp gap
        (by linarith : 3*ε≤w) (by nlinarith only [tw y,mul_pos (tp y) wp]) (big y) bp.le hH Hpos
        (p:=p) (q:=q)
      have a₁ := interv l hl
      have a₂ := interv l' hl'
      have near (u v : Fin J) (au : g*(p i.succ-t u)≤5*w*t u)
          (av : -(5*w*t v)≤g*(p i.succ-t v)) : g*(t v-t u)≤20*w*a := by
        nlinarith only [au,av,mul_le_mul_of_nonneg_left (range u).2 wp.le,
          mul_le_mul_of_nonneg_left (range v).2 wp.le]
      have precise (u v : Fin J) : g*(t v-t u) = 100*w*a*((v.val:ℝ)-u.val) := by
        dsimp [g,t]; field_simp; ring
      have close (u v : Fin J) (h : g*(t v-t u)≤20*w*a) : v.val≤u.val := by
        apply le_of_not_gt
        intro far
        have e : (u.val:ℝ)+1 ≤ v.val := by exact_mod_cast (Nat.succ_le_of_lt far)
        rw [precise] at h
        have W : 0<w*a := mul_pos wp ap
        nlinarith only [W,h,mul_le_mul_of_nonneg_left e W.le]
      exact Fin.ext (le_antisymm (close _ _ (near _ _ a₂.2 a₁.1)) (close _ _ (near _ _ a₁.2 a₂.1))) }
  refine ⟨F,fun M i l => anchored_named_cost _ i hc he (by norm_num) le_rfl (tp l).le (tone l) wp
    (slacks C M i (tp l) (tone l) wp (by linarith) (tw l) (big l)) ?_⟩
  have rn : 0≤(c:ℝ)*log 10 := mul_nonneg c.coe_nonneg (log_nonneg (by norm_num))
  norm_num
  dsimp [w]
  nlinarith [sq_sqrt rn,mul_nonneg he.le (sqrt_nonneg ((c:ℝ)*log 10))]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch.Labeled

