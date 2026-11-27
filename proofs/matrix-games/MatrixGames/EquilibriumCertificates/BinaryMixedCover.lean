import MatrixGames.EquilibriumCertificates.DirectedIntervalGrid
import MatrixGames.EquilibriumCertificates.BinaryMixedGeometry
import MatrixGames.EquilibriumCertificates.BinaryQuarticProfile

/-! # A local finite cover for two-by-two games

For each coordinate, two adjacent grid points bracket the exact saddle.
The sign of the interaction chooses the point that multiplies the smaller
regret weight on the opposite strategy. -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Finset Set Real CommonAnswer AdaptiveExperiment
open scoped ENNReal NNReal
noncomputable section

private def leftEnd (a U : ℝ) := max 0 (a-6*U)
private def rightEnd (a U : ℝ) := min 1 (a+6*U)

private theorem ends {a U x : ℝ} (hx : x∈Set.Icc 0 1) (shift : |x-a|≤6*U) :
    x∈Set.Icc (leftEnd a U) (rightEnd a U) := by
  obtain ⟨l,b⟩ := abs_le.mp shift
  exact ⟨max_le hx.1 (by linarith),le_min hx.2 (by linarith)⟩

private theorem from_ends {a U x : ℝ} (hx : x∈Set.Icc (leftEnd a U) (rightEnd a U)) :
    x∈Set.Icc (0:ℝ) 1 ∧ |x-a|≤6*U := by
  have xl := hx.1; have xb := hx.2
  exact ⟨⟨(le_max_left _ _).trans xl,xb.trans (min_le_left _ _)⟩,abs_le.mpr
    ⟨by linarith [(le_max_right 0 (a-6*U)).trans xl],by linarith [xb.trans (min_le_right 1 (a+6*U))]⟩⟩

private theorem side_regret {a U x y ε : ℝ} (hx : x∈Set.Icc 0 1) (he : 0≤ε)
    (localx : |x-a|≤6*U) (side : if a≤1/2 then y≤0 else 0≤y)
    (tight : 7*max (edge a) U*|y|≤ε) : (1-x)*y≤ε ∧ -x*y≤ε := by
  have ⟨l,b⟩ := abs_le.mp localx
  have widthU := le_max_right (edge a) U
  have widthe := le_max_left (edge a) U
  by_cases small : a≤1/2
  · rw [if_pos small] at side; rw [abs_of_nonpos side] at tight
    have e : edge a=a := min_eq_left (by linarith)
    have lw : a≤max (edge a) U := e.symm.le.trans widthe
    refine ⟨(mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2) side).trans he,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right (show x≤7*max (edge a) U by linarith) (neg_nonneg.mpr side),tight]
  · rw [if_neg small] at side; rw [abs_of_nonneg side] at tight
    have e : edge a=1-a := min_eq_right (by linarith)
    have lw : 1-a≤max (edge a) U := e.symm.le.trans widthe
    refine ⟨?_,(mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1) side).trans he⟩
    exact (mul_le_mul_of_nonneg_right (show 1-x≤7*max (edge a) U by linarith) side).trans tight

private def allAnswers (G F : Finset ℝ) : Finset (Answer 2 2) :=
  corners ∪ ((G.product F).image fun pq => (mix pq.1,mix pq.2))

theorem binary_cover (A : Board) {r ε : ℝ} (hr : 0<r) (he : 0<ε) :
    let h := interaction A
    let P := anchoredWidth h (pNum A) r
    let Q := anchoredWidth h (qNum A) r
    ∃ G : Finset (Answer 2 2), (G.card:ℝ) ≤ 180000*(max 1 (r*P/ε))*(max 1 (r*Q/ε)) ∧
      ∀ B : Board, cube A r B → ∃ g∈G, Good B ε g.1 g.2 := by
  classical
  let h := interaction A
  let a := anchor h (pNum A); let b := anchor h (qNum A)
  let U := movement |h| r
  let P := max (edge a) U; let Q := max (edge b) U
  have up : 0<U := movement_pos (abs_nonneg h) hr
  have pp : 0<P := up.trans_le (le_max_right _ _); have qp : 0<Q := up.trans_le (le_max_right _ _)
  let wp := ε*U/(35*r*Q); let wq := ε*U/(35*r*P)
  have wp0 : 0<wp := div_pos (mul_pos he up) (by positivity)
  have wq0 : 0<wq := div_pos (mul_pos he up) (by positivity)
  let G (a z : ℝ) := intervalGrid (leftEnd a U) (rightEnd a U) z
  have hab (a : ℝ) (unit : a∈Set.Icc 0 1) : leftEnd a U ≤ rightEnd a U := by
    have e := ends (a:=a) unit (show |a-a|≤6*U by simp [up.le]); exact e.1.trans e.2
  have count (a z X : ℝ) (unit : a∈Set.Icc 0 1) (zp : 0<z) (xp : 0<X) (eq : z=ε*U/(35*r*X)) :
      ((G a z).card:ℝ) ≤ 422*max 1 (r*X/ε) := by
    have size := intervalGrid_card (hab a unit) zp
    apply size.trans
    have width : rightEnd a U-leftEnd a U≤12*U := by
      unfold rightEnd leftEnd; linarith only [min_le_right 1 (a+6*U),le_max_right 0 (a-6*U)]
    have calcW : 12*U/z=420*(r*X/ε) := by rw [eq]; field_simp; ring
    have ub := div_le_div_of_nonneg_right width zp.le; rw [calcW] at ub
    linarith only [ub,le_max_left (1:ℝ) (r*X/ε),le_max_right (1:ℝ) (r*X/ε)]
  have ap := anchor_in h (pNum A); have bp := anchor_in h (qNum A)
  let L := allAnswers (G a wp) (G b wq)
  refine ⟨L,?_,?_⟩
  · have size : L.card ≤ 4+(G a wp).card*(G b wq).card := by
      apply (Finset.card_union_le ..).trans (Nat.add_le_add corners_card _)
      exact card_image_le.trans (Finset.card_product (s:=G a wp) (t:=G b wq)).le
    have c1 := count a wp Q ap wp0 qp rfl; have c2 := count b wq P bp wq0 pp rfl
    let X := max 1 (r*P/ε); let Y := max 1 (r*Q/ε)
    have x1 : 1≤X := le_max_left _ _; have y1 : 1≤Y := le_max_left _ _
    have bd := mul_le_mul c1 c2 (Nat.cast_nonneg _) (by positivity : 0≤422*max 1 (r*Q/ε))
    have xy : 1≤X*Y := one_le_mul_of_one_le_of_one_le x1 y1
    have cost : (L.card:ℝ) ≤ 4+(G a wp).card*(G b wq).card := by exact_mod_cast size
    change (L.card:ℝ)≤180000*X*Y
    change _ ≤ (422*Y)*(422*X) at bd
    nlinarith only [cost,bd,xy]
  · intro B inside
    by_cases pure : pureSaddle B
    · obtain ⟨p,hp,q,hq,g⟩ := pure
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp hq
      refine ⟨(mix p,mix q),Finset.mem_union_left _ ?_,g.1,g.2.1,fun i => (g.2.2.1 i).trans he.le,
        fun j => (g.2.2.2 j).trans he.le⟩
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> simp [corners]
    · have mixed := (no_pure_iff B).mp pure
      obtain ⟨hn,pr,qr⟩ := mixed_parameters mixed
      obtain ⟨pl,ql⟩ := mixed_localization mixed inside
      let x := pNum B/interaction B; let y := qNum B/interaction B
      obtain ⟨p,pm,pe,ps⟩ := signed_round (ends pr pl) wp0 (-interaction B) (b≤1/2)
      obtain ⟨q,qm,qe,qs⟩ := signed_round (ends qr ql) wq0 (interaction B) (a≤1/2)
      obtain ⟨pi,pshift⟩ := from_ends (intervalGrid_mem (hab a ap) wp0 pm)
      obtain ⟨qi,qshift⟩ := from_ends (intervalGrid_mem (hab b bp) wq0 qm)
      refine ⟨(mix p,mix q),Finset.mem_union_right _ (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨pm,qm⟩,rfl⟩),?_⟩
      have bound (D w t : ℝ) (dp : 0<D) (size : |t|≤w) (eq : w=ε*U/(35*r*D)) :
          7*D*|interaction B*t|≤ε := by
        have height : |interaction B| * U≤5*r := effective_height hr inside
        rw [abs_mul]
        apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left size (abs_nonneg _)) (by positivity : 0≤7*D)).trans
        rw [eq,show 7*D*(|interaction B| * (ε*U/(35*r*D)))=
            (|interaction B| * U)*(ε/(5*r)) by field_simp; ring]
        apply (mul_le_mul_of_nonneg_right height (by positivity : 0≤ε/(5*r))).trans
        exact (show 5*r*(ε/(5*r))=ε by field_simp).le
      have rr := side_regret pi he.le pshift qs (bound P wq (q-y) pp qe rfl)
      have nc : 7*Q*|(-interaction B)*(p-x)|≤ε := by simpa only [neg_mul,abs_neg] using bound Q wp (p-x) qp pe rfl
      have cc := side_regret qi he.le qshift ps nc
      have ei : interaction B*(q-y)=interaction B*q-qNum B := by dsimp [y]; rw [mul_sub,mul_div_cancel₀ _ hn]
      have ej : (-interaction B)*(p-x)= -(interaction B*p-pNum B) := by dsimp [x]; rw [neg_mul,mul_sub,mul_div_cancel₀ _ hn]
      apply (valid_iff pi.1 pi.2 qi.1 qi.2).mpr
      rw [←ei]
      change _ ∧ _ at cc
      rw [ej] at cc
      exact ⟨rr.1,rr.2,by linarith only [cc.1],by linarith only [cc.2]⟩

end
end GameUniqueness.EquilibriumCertificates.BinaryGame
