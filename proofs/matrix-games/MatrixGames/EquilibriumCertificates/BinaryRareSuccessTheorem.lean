import MatrixGames.EquilibriumCertificates.BinaryMixedCover
import MatrixGames.EquilibriumCertificates.BinaryMixedPacking
import MatrixGames.EquilibriumCertificates.PairedActionCoverage

/-! # Pointwise finite-confidence complexity in every two-by-two game

At sufficiently small success probability the sampling cost is comparable
to the success probability times one plus the noise variance divided by
the square of the larger of the cycle distance and the explicit quartic root. -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Real Set CommonAnswer AdaptiveExperiment
open scoped NNReal ENNReal
noncomputable section

def profileRadius (A : Board) (ε α : ℝ) := max (cycleDistance A) (boardRoot A ε α)

private theorem low_cost (A : Board) {ε α : ℝ} {c : ℝ≥0} (he : 0<ε) (hc : 0<c)
    (ha : 0<α) (hl : α<1) :
    let R := profileRadius A ε α
    ENNReal.ofReal (α*(1+(c:ℝ)/R^2)/(6400*8100^2)) ≤ pointwise A c ε (1-α) := by
  let t := boardRoot A ε α; let R := profileRadius A ε α
  have tp : 0<t := boardRoot_pos A he ha
  have rt : t≤R := le_max_right _ _
  have rp : 0<R := tp.trans_le rt
  have id : α*capacity A ε t=1 := cap_at_root A he ha hl
  have act : 1<capacity A ε t := by
    by_contra! off; nlinarith only [id,mul_le_mul_of_nonneg_left off ha.le,hl]
  have ls : t≤8100*R := by linarith
  have grow := capacity_growth A he tp ls act
  have numerous : 8100≤α*capacity A ε (8100*R) := by
    have product := mul_le_mul_of_nonneg_left grow ha.le
    have unit := congrArg (fun z:ℝ => (8100*R)*z) id
    have cmp : t*8100 ≤ t*(α*capacity A ε (8100*R)) := calc
      _ ≤ (8100*R)*1 := by linarith only [rt]
      _ = α*(8100*R*capacity A ε t) := by rw [←id]; ring
      _ ≤ _ := product.trans_eq (by ring)
    exact (mul_le_mul_iff_of_pos_left tp).mp cmp
  have reach := (le_max_left (cycleDistance A) t).trans (show R≤8100*R by linarith)
  have stat := binary_packing A (show 0<8100*R by positivity) he hc ha hl.le reach numerous
  have first : ENNReal.ofReal α ≤ pointwise A c ε (1-α) := by
    have cov := pointwise_ge_paired_action_coverage A c ε (1-α)
    norm_num at cov
    rw [show α=1-(1-α) by ring,ENNReal.ofReal_sub 1 (by linarith : 0≤1-α),ENNReal.ofReal_one]
    simpa only [sub_sub_cancel] using tsub_le_iff_right.mpr cov
  change ENNReal.ofReal (α*(1+(c:ℝ)/R^2)/(6400*8100^2)) ≤ _
  by_cases small : (c:ℝ)≤R^2
  · apply le_trans (ENNReal.ofReal_le_ofReal _) first
    have h := (div_le_one (sq_pos_of_pos rp)).2 small
    nlinarith only [mul_le_mul_of_nonneg_left h ha.le,ha]
  · apply le_trans (ENNReal.ofReal_le_ofReal _) stat
    have h := (one_le_div (sq_pos_of_pos rp)).2 (le_of_not_ge small)
    have eq : (c:ℝ)*α/(3200*(8100*R)^2)=α*((c:ℝ)/R^2)/(3200*8100^2) := by ring
    rw [eq]; nlinarith only [mul_le_mul_of_nonneg_left h ha.le]

private theorem high_cost (A : Board) {ε α : ℝ} {c : ℝ≥0} (he : 0<ε) (hc : 0<c)
    (ha : 0<α) (tiny : α≤1/720000) :
    let R := profileRadius A ε α
    pointwise A c ε (1-α) ≤ ENNReal.ofReal (32*α*(1+8*log 128*720000^2*(c:ℝ)/R^2)) := by
  classical
  let t := boardRoot A ε α; let R := profileRadius A ε α; let r := R/720000
  have tp : 0<t := boardRoot_pos A he ha
  have rt : t≤R := le_max_right _ _
  have rp : 0<R := tp.trans_le rt
  have smallr : 0<r := div_pos rp (by norm_num)
  have hl : α<1 := by linarith
  have upper : pointwise A c ε (1-α) ≤ ENNReal.ofReal (32*α*CubeTest.batch 2 2 r c) := by
    by_cases dsmall : cycleDistance A≤t
    · have eq : R=t := max_eq_right dsmall
      have rs : r≤t := by dsimp [r]; rw [eq]; linarith
      have cap : (360000*α)*capacity A ε r ≤ 1 := by
        rcases le_or_gt (capacity A ε r) 1 with little|big
        · nlinarith only [mul_le_mul_of_nonneg_left little ha.le,tiny]
        · have g := capacity_growth A he smallr rs big
          have id : α*capacity A ε t=1 := cap_at_root A he ha hl
          have rigid : 720000*r=t := by dsimp [r]; rw [eq]; ring
          have bound : r*((720000*α)*capacity A ε r) ≤ r := by
            nlinarith only [mul_le_mul_of_nonneg_left g ha.le,congrArg (fun y:ℝ => α*y*capacity A ε r) rigid,
              congrArg (fun y:ℝ => r*y) id]
          have c1 := (mul_le_mul_iff_of_pos_left smallr).mp (show r*((720000*α)*capacity A ε r)≤r*1 by simpa using bound)
          nlinarith only [c1,mul_nonneg ha.le (zero_le_one.trans (capacity_one A ε r))]
      obtain ⟨G,size,cover⟩ := binary_cover A smallr he
      have count : (G.card:ℝ)≤180000*capacity A ε r := size.trans_eq (mul_assoc ..)
      exact (CubeTest.lottery_cost A G smallr hc he ha (by linarith)
        (by nlinarith only [cap,mul_le_mul_of_nonneg_left count ha.le]) cover).trans_eq (by congr 1; ring)
    · apply pure_corner_upper A smallr _ he hc ha (by linarith)
      have eq : R=cycleDistance A := max_eq_left (le_of_not_ge dsmall)
      dsimp [r]; rw [←eq]; linarith
  apply upper.trans (ENNReal.ofReal_le_ofReal _)
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤32*α)
  have lp : 0≤log 128 := log_nonneg (by norm_num)
  have D : 0≤8*(c:ℝ)*log (32*(2:ℝ)*2)/r^2 := by norm_num; positivity
  have step := (Nat.ceil_lt_add_one D).le
  change (⌈8*(c:ℝ)*log (32*(2:ℝ)*2)/r^2⌉₊:ℝ)≤_
  apply step.trans_eq
  norm_num; dsimp [r]; ring

/-- The comparison constants are universal. All costs are pointwise infima
over globally correct adaptive rules in the independent sub-Gaussian model. -/
theorem binary_rare_success_bounds (A : Board) {ε α : ℝ} {c : ℝ≥0} (he : 0<ε) (hc : 0<c)
    (ha : 0<α) (tiny : α≤1/720000) :
    let R := profileRadius A ε α
    ENNReal.ofReal (α*(1+(c:ℝ)/R^2)/(6400*8100^2)) ≤ pointwise A c ε (1-α) ∧
    pointwise A c ε (1-α) ≤ ENNReal.ofReal (32*α*(1+8*log 128*720000^2*(c:ℝ)/R^2)) :=
  ⟨low_cost A he hc ha (by linarith),high_cost A he hc ha tiny⟩

end
end GameUniqueness.EquilibriumCertificates.BinaryGame
