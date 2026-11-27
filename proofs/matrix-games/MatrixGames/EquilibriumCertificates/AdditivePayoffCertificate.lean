import MatrixGames.EquilibriumCertificates.RandomBoardCertificates
import MatrixGames.EquilibriumCertificates.UnilateralDesign
import MatrixGames.EquilibriumCertificates.ScoreTrimming
import MatrixGames.EquilibriumCertificates.PointwiseCertificateTheorem

/-! # Explicit certificate for additive payoff matrices -/
namespace GameUniqueness.EquilibriumCertificates
open MeasureTheory Set Real
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I] [DecidableEq I]

def additivePayoff (u : R → ℝ) (v : C → ℝ) (i : R) (j : C) := u i+v j

omit [Fintype R] in
private theorem additive_row (u : R → ℝ) (v : C → ℝ) {q : C → ℝ} (hq : IsStrategy q) (i : R) :
    rowPay (additivePayoff u v) q i = u i+∑ j, v j*q j := by
  simp [rowPay,additivePayoff,add_mul,Finset.sum_add_distrib,←Finset.mul_sum,hq.2]

omit [Fintype C] in
private theorem additive_column (u : R → ℝ) (v : C → ℝ) {p : R → ℝ} (hp : IsStrategy p) (j : C) :
    colPay (additivePayoff u v) p j = (∑ i, p i*u i)+v j := by
  simp [colPay,additivePayoff,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hp.2]

private theorem additive_baseline (u : R → ℝ) (v : C → ℝ) {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) : baseline (additivePayoff u v) p q =
      (∑ i, p i*u i)+ ∑ j, v j*q j := by
  simp [baseline,additive_row u v hq,mul_add, Finset.sum_add_distrib,←Finset.sum_mul,hp.2]

private theorem additive_row_slack (u : R → ℝ) (v : C → ℝ) (ε : ℝ) {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) (i : R) :
    rowSlack (additivePayoff u v) ε p q i = ε+(∑ k, p k*u k)-u i := by
  rw [rowSlack,additive_baseline u v hp hq,additive_row u v hq]; ring

private theorem additive_col_slack (u : R → ℝ) (v : C → ℝ) (ε : ℝ) {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) (j : C) :
    colSlack (additivePayoff u v) ε p q j = ε+v j-(∑ l, v l*q l) := by
  rw [colSlack,additive_baseline u v hp hq,additive_column u v hp]; ring

/-- The squared mass outside a distinguished coordinate pays for the loss
from the other coordinates. The universal factor two is attained on a
uniform two-action simplex with equal weights. -/
theorem weighted_deviation_squares (p w : I → ℝ) (hp : IsStrategy p) (k : I)
    (hw : ∀ i, 0 ≤ w i) (largest : ∀ i, w i ≤ w k) :
    (∑ i ∈ Finset.univ.erase k, w i) ≤ 2 * ∑ i, w i * (1-p i)^2 := by
  classical
  let J := Finset.univ.erase k
  have mass : ∑ i ∈ J, p i = 1-p k := by
    linarith [Finset.sum_erase_add Finset.univ p (Finset.mem_univ k), hp.2]
  have saved : (∑ i ∈ J, w i * (p i)^2) ≤ w k * (1-p k)^2 := calc
    _ ≤ ∑ i ∈ J, (w k * (1-p k)) * p i := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : p i ≤ 1-p k := (Finset.single_le_sum (fun j _ => hp.1 j) hi).trans_eq mass
      calc
        _ ≤ w k * (p i)^2 := mul_le_mul_of_nonneg_right (largest i) (sq_nonneg _)
        _ ≤ _ := by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' (hw k)) (hp.1 i)
    _ = _ := by rw [← Finset.mul_sum, mass]; ring
  have split : (∑ i ∈ J, w i) ≤ 2 * ((∑ i ∈ J, w i * (1-p i)^2) +
          ∑ i ∈ J, w i * (p i)^2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_nonneg (hw i) (sq_nonneg (2*p i-1))]
  change (∑ i ∈ J, w i) ≤ _
  rw [← Finset.sum_erase_add Finset.univ (fun i => w i * (1-p i)^2) (Finset.mem_univ k)]
  exact split.trans (by dsimp only [J] at *; linarith)

private theorem margin_sum_lower (p s d : I → ℝ) (hp : IsStrategy p) (k : I)
    (hd : ∀ i, 0<d i) (hmax : ∀ i, d k≤d i) (hs : ∀ i, p i<1 → 0<s i)
    (hds : ∀ i, s i≤d i) :
    (∑ i ∈ Finset.univ.erase k, 1/(d i)^2) ≤
      2*∑ i, if p i<1 then (1-p i)^2/(s i)^2 else 0 := by
  have trim := weighted_deviation_squares p (fun i => 1/(d i)^2) hp k
    (fun _ => by positivity) (fun i => one_div_le_one_div_of_le (sq_pos_of_pos (hd k))
      (pow_le_pow_left₀ (hd k).le (hmax i) _))
  apply trim.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : p i < 1
  · simp only [if_pos hi]
    change (1 / d i ^ 2) * (1-p i)^2 ≤ _
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (hs i hi))
      (pow_le_pow_left₀ (hs i hi).le (hds i) 2)
  · have hle : p i ≤ 1 := (Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans_eq hp.2
    simp [hi, le_antisymm hle (le_of_not_gt hi)]

def additiveGapSum (u : R → ℝ) (v : C → ℝ) [DecidableEq R] [DecidableEq C]
    (i₀ : R) (j₀ : C) (ε : ℝ) : ℝ :=
  (∑ i ∈ Finset.univ.erase i₀, 1/(ε+u i₀-u i)^2) +
  ∑ j ∈ Finset.univ.erase j₀, 1/(ε+v j-v j₀)^2

omit [DecidableEq I] in
private theorem nonempty_support {p : I → ℝ} (hp : IsStrategy p) : 1≤(support p).card := by
  apply Finset.card_pos.mpr
  by_contra! hn
  have h i : p i=0 := le_antisymm (le_of_not_gt fun g => hn ⟨i,by simpa [support] using g⟩) (hp.1 i)
  have eq := hp.2; simp [h] at eq

variable [DecidableEq R] [DecidableEq C]

private theorem additive_precision_lower (u : R → ℝ) (v : C → ℝ) (i₀ : R) (j₀ : C)
    (bestR : ∀ i, u i≤u i₀) (bestC : ∀ j, v j₀≤v j) {ε : ℝ} (hε : 0<ε)
    (η : ℝ) (x : StrictAnswer (additivePayoff u v) ε) :
    ENNReal.ofReal (η^2 * additiveGapSum u v i₀ j₀ ε / 2) ≤ precision η x := by
  have rowB : (∑ i, x.p i*u i) ≤ u i₀ := calc
    _ ≤ ∑ i, x.p i*u i₀ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (bestR i) (x.rowStrategy.1 i)
    _ = _ := by rw [←Finset.sum_mul,x.rowStrategy.2,one_mul]
  have colB : v j₀ ≤ ∑ j, v j*x.q j := calc
    _ = ∑ j, v j₀*x.q j := by rw [←Finset.mul_sum,x.colStrategy.2,mul_one]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (bestC j) (x.colStrategy.1 j)
  have r := margin_sum_lower x.p (rowSlack _ ε x.p x.q) (fun i => ε+u i₀-u i) x.rowStrategy i₀
    (fun i => by dsimp only; linarith [bestR i]) (fun i => by dsimp only; linarith [bestR i]) x.rowStrict
    (fun i => by rw [additive_row_slack _ _ _ x.rowStrategy x.colStrategy]; dsimp only; linarith)
  have c := margin_sum_lower x.q (colSlack _ ε x.p x.q) (fun j => ε+v j-v j₀) x.colStrategy j₀
    (fun j => by dsimp only; linarith [bestC j]) (fun j => by dsimp only; linarith [bestC j]) x.colStrict
    (fun j => by rw [additive_col_slack _ _ _ x.rowStrategy x.colStrategy]; dsimp only; linarith)
  unfold precision additiveGapSum
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg η)
  linarith

private theorem unitStrategy (i : I) : IsStrategy (unitWeight i) := by
  refine ⟨fun j => ?_,?_⟩
  · unfold unitWeight; split <;> norm_num
  · simp [unitWeight]

private theorem unit_support (i : I) : support (unitWeight i) = {i} := by
  ext j; simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,unitWeight]
  by_cases h : j=i <;> simp [h]

def pureAdditiveAnswer (u : R → ℝ) (v : C → ℝ) (i₀ : R) (j₀ : C)
    (bestR : ∀ i, u i≤u i₀) (bestC : ∀ j, v j₀≤v j) {ε : ℝ} (hε : 0<ε) :
    StrictAnswer (additivePayoff u v) ε where
  p := unitWeight i₀
  q := unitWeight j₀
  rowStrategy := unitStrategy i₀
  colStrategy := unitStrategy j₀
  rowStrict i _ := by
    rw [additive_row_slack _ _ _ (unitStrategy i₀) (unitStrategy j₀)]
    simp [unitWeight,ite_mul]; linarith [bestR i]
  colStrict j _ := by
    rw [additive_col_slack _ _ _ (unitStrategy i₀) (unitStrategy j₀)]
    simp [unitWeight,mul_ite]; linarith [bestC j]

theorem pure_additive_cost (u : R → ℝ) (v : C → ℝ) (i₀ : R) (j₀ : C)
    (bestR : ∀ i, u i≤u i₀) (bestC : ∀ j, v j₀≤v j) {ε : ℝ} (hε : 0<ε) (η : ℝ) :
    let x := pureAdditiveAnswer u v i₀ j₀ bestR bestC hε
    footprint x = cellCount (Fintype.card R) (Fintype.card C) 1 1 ∧
    precision η x = ENNReal.ofReal (η^2*additiveGapSum u v i₀ j₀ ε) := by
  let x := pureAdditiveAnswer u v i₀ j₀ bestR bestC hε
  constructor
  · simp [footprint,pureAdditiveAnswer,unit_support]
  · have r (i) : rowSlack (additivePayoff u v) ε x.p x.q i = ε+u i₀-u i := by
      rw [additive_row_slack _ _ _ x.rowStrategy x.colStrategy]; simp [x,pureAdditiveAnswer,unitWeight,ite_mul]
    have c (j) : colSlack (additivePayoff u v) ε x.p x.q j = ε+v j-v j₀ := by
      rw [additive_col_slack _ _ _ x.rowStrategy x.colStrategy]; simp [x,pureAdditiveAnswer,unitWeight,mul_ite]
    change precision η x = _
    unfold precision additiveGapSum
    simp only [r,c]
    congr 2
    congr 1
    · rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
      simp only [x,pureAdditiveAnswer,unitWeight,if_pos rfl,ite_true,lt_self_iff_false,ite_false,add_zero]
      exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    · rw [←Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
      simp only [x,pureAdditiveAnswer,unitWeight,if_pos rfl,ite_true,lt_self_iff_false,ite_false,add_zero]
      exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]

/-- Additive payoffs have a closed certificate formula to within the sharp factor two
for every positive tolerance, every confidence price, and arbitrary ties. -/
theorem additive_certificate_bounds_sharp (u : R → ℝ) (v : C → ℝ) (i₀ : R) (j₀ : C)
    (bestR : ∀ i, u i≤u i₀) (bestC : ∀ j, v j₀≤v j) {ε : ℝ} (hε : 0<ε) (η : ℝ) (L : ℝ≥0∞) :
    let K := (cellCount (Fintype.card R) (Fintype.card C) 1 1 : ℝ≥0∞)
    let H := η^2*additiveGapSum u v i₀ j₀ ε
    K + L*ENNReal.ofReal (H/2) ≤ certificateEnvelope (additivePayoff u v) ε η L ∧
    certificateEnvelope (additivePayoff u v) ε η L ≤ K + L*ENNReal.ofReal H := by
  constructor
  · apply le_iInf; intro x
    refine add_le_add ?_ (mul_le_mul_left' (additive_precision_lower u v i₀ j₀ bestR bestC hε η x) L)
    exact_mod_cast cellCount_mono (nonempty_support x.rowStrategy) (nonempty_support x.colStrategy)
      (Finset.card_le_univ _) (Finset.card_le_univ _)
  · let x := pureAdditiveAnswer u v i₀ j₀ bestR bestC hε
    have hc := pure_additive_cost u v i₀ j₀ bestR bestC hε η
    refine (iInf_le (fun x : StrictAnswer (additivePayoff u v) ε => (footprint x:ℝ≥0∞)+L*precision η x) x).trans_eq ?_
    rw [show footprint x = _ from hc.1,show precision η x = _ from hc.2]

/-- Additive payoffs have a closed certificate formula to within factor four
for every positive tolerance, every confidence price, and arbitrary ties. -/
theorem additive_certificate_bounds (u : R → ℝ) (v : C → ℝ) (i₀ : R) (j₀ : C)
    (bestR : ∀ i, u i≤u i₀) (bestC : ∀ j, v j₀≤v j) {ε : ℝ} (hε : 0<ε) (η : ℝ) (L : ℝ≥0∞) :
    let K := (cellCount (Fintype.card R) (Fintype.card C) 1 1 : ℝ≥0∞)
    let H := η^2*additiveGapSum u v i₀ j₀ ε
    K + L*ENNReal.ofReal (H/4) ≤ certificateEnvelope (additivePayoff u v) ε η L ∧
    certificateEnvelope (additivePayoff u v) ε η L ≤ K + L*ENNReal.ofReal H := by

  have h := additive_certificate_bounds_sharp u v i₀ j₀ bestR bestC hε η L
  refine ⟨le_trans (add_le_add_left (mul_le_mul_left' (ENNReal.ofReal_le_ofReal ?_) L) _) h.1, h.2⟩
  have gap : 0 ≤ additiveGapSum u v i₀ j₀ ε := by unfold additiveGapSum; positivity
  nlinarith [mul_nonneg (sq_nonneg η) gap]

/-- Explicit pointwise complexity for every additive matrix. The confidence
formula includes all ties, and the algorithms in the operational optimum must
remain correct on arbitrary, possibly nonadditive alternatives. -/
theorem additive_pointwise_bounds {n m : ℕ} [Nontrivial (Fin n)] [Nontrivial (Fin m)] [NeZero n] [NeZero m]
    (u : Fin n → ℝ) (v : Fin m → ℝ) (i₀ : Fin n) (j₀ : Fin m)
    (bestR : ∀ i, u i≤u i₀) (bestC : ∀ j, v j₀≤v j) {ε δ : ℝ} {c : ℝ≥0}
    (hε : 0<ε) (hδ : 0<δ) (hc : 0<c) (small : δ≤1/10) :
    let F := ((n+m-1:ℕ):ℝ≥0∞) + ENNReal.ofReal (log (1/δ)) *
      ENNReal.ofReal ((c:ℝ)*additiveGapSum u v i₀ j₀ ε)
    F ≤ (4*ENNReal.ofReal AdaptiveExperiment.extractionConstant)*
      AdaptiveExperiment.pointwise (additivePayoff u v) c ε δ ∧
    AdaptiveExperiment.pointwise (additivePayoff u v) c ε δ ≤ 27648*F := by
  let L := ENNReal.ofReal (log (1/δ))
  let H := (c:ℝ)*additiveGapSum u v i₀ j₀ ε
  let K := ((n+m-1:ℕ):ℝ≥0∞)
  have kc : cellCount (Fintype.card (Fin n)) (Fintype.card (Fin m)) 1 1 = n+m-1 := by
    simp [cellCount]; have := NeZero.pos n; omega
  have side := additive_certificate_bounds u v i₀ j₀ bestR bestC hε (sqrt c) L
  simp only [kc,sq_sqrt (show 0≤(c:ℝ) from c.property)] at side
  have main := AdaptiveExperiment.pointwise_certificate_bounds (additivePayoff u v) hc hε hδ small
  have hm : ENNReal.ofReal H = 4*ENNReal.ofReal (H/4) := by
    rw [←show ENNReal.ofReal (4:ℝ) = 4 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have compare : K + L*ENNReal.ofReal H ≤ 4*(K+L*ENNReal.ofReal (H/4)) := by
    rw [mul_add,mul_left_comm (4:ℝ≥0∞) L,←hm]
    exact add_le_add_right (by simpa using mul_le_mul_right' (by norm_num : (1:ℝ≥0∞)≤4) K) _
  refine ⟨?_,main.2.trans (mul_le_mul_left' side.2 _)⟩
  refine compare.trans ((mul_le_mul_left' (side.1.trans main.1) (4:ℝ≥0∞)).trans_eq ?_)
  rw [mul_assoc]

end
/-- At unit tolerance and unit noise, the uniform pair on the additive zero
two-by-two board has precision one, while its specified pure saddle has
precision two. The factor one half in the additive comparison is attained. -/
theorem binary_additive_half_attained :
    let z : Fin 2 → ℝ := fun _ => 0
    let y := pureAdditiveAnswer z z 0 0 (fun _ => le_rfl) (fun _ => le_rfl) (by norm_num : (0:ℝ)<1)
    ∃ x : StrictAnswer (additivePayoff z z) 1,
      (∀ i, x.p i = 1/2 ∧ x.q i = 1/2) ∧
      precision 1 x = 1 ∧ precision 1 y = 2 := by
  dsimp only
  let z : Fin 2 → ℝ := fun _ => 0
  let w : Fin 2 → ℝ := fun _ => 1/2
  have simplex : IsStrategy w := by
    constructor
    · intro i; norm_num [w]
    · norm_num [w, Fin.sum_univ_two]
  let x : StrictAnswer (additivePayoff z z) 1 := {
    p := w, q := w, rowStrategy := simplex, colStrategy := simplex,
    rowStrict := by intro i _; norm_num [rowSlack, baseline, rowPay, additivePayoff, z],
    colStrict := by intro i _; norm_num [colSlack, baseline, rowPay, colPay, additivePayoff, z] }
  refine ⟨x, fun _ => ⟨rfl,rfl⟩, ?_, ?_⟩
  · norm_num [precision, x, w, rowSlack, colSlack, baseline, rowPay, colPay, additivePayoff, z, Fin.sum_univ_two]
  · norm_num [precision, pureAdditiveAnswer, unitWeight, rowSlack, colSlack, baseline, rowPay, colPay,
      additivePayoff, Fin.sum_univ_two]

end GameUniqueness.EquilibriumCertificates
