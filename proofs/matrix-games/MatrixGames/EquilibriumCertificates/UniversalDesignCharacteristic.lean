import MatrixGames.EquilibriumCertificates.SharpDesignTime
import MatrixGames.EquilibriumCertificates.MonotoneMatrixMinimax
import Mathlib.Topology.Algebra.Module.FiniteDimension

open MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal
namespace GameUniqueness.EquilibriumCertificates
noncomputable section
variable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I]

private abbrev Pairs (R C : Type*) := (R → ℝ) × (C → ℝ)

private def form (f : R → ℝ) (g : C → ℝ) : Pairs R C →L[ℝ] ℝ :=
  (∑ i, f i • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (R → ℝ) (C → ℝ)))) +
  (∑ j, g j • ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (R → ℝ) (C → ℝ))))

private theorem form_eval (f : R → ℝ) (g : C → ℝ) (x : Pairs R C) :
    form f g x = (∑ i, x.1 i*f i) + ∑ j, x.2 j*g j := by
  simp [form,ContinuousLinearMap.sum_apply,mul_comm]

private def bonus (g : ℝ → ℝ) (p q : I → ℝ) := ∑ i, q i*g (p i)

private theorem bonus_monotone (g : ℝ → ℝ) (anti : Antitone g) (p q : I → ℝ) :
    bonus g p p - bonus g p q + (bonus g q q - bonus g q p) ≤ 0 := by
  have term i : (p i-q i)*(g (p i)-g (q i)) ≤ 0 := by
    rcases le_total (p i) (q i) with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (anti h))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (anti h))
  unfold bonus
  simp only [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro i _; nlinarith [term i]

private def field (A : R → C → ℝ) (g : ℝ → ℝ) (z : Pairs R C) :=
  form (fun i => -rowPay A z.2 i-g (z.1 i)) (fun j => colPay A z.1 j-g (z.2 j))

private theorem field_eval (A : R → C → ℝ) (g : ℝ → ℝ) (z w : Pairs R C) :
    field A g z w = -baseline A w.1 z.2 + baseline A z.1 w.2 -
      bonus g z.1 w.1 - bonus g z.2 w.2 := by
  unfold field
  rw [form_eval,baseline,baseline,expectedPay_comm A z.1 w.2]
  simp only [mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,bonus,
    mul_comm (colPay A z.1 _) (w.2 _)]
  ring

private theorem unit_strat [DecidableEq I] (i : I) : IsStrategy (unitWeight i) := by
  refine ⟨fun j => ?_,?_⟩
  · unfold unitWeight; split <;> norm_num
  · simp [unitWeight]

/-- Finite minimax guarantees simultaneous regularized best-response
inequalities for every continuous decreasing coordinate bonus. -/
theorem monotone_bonus_strategy [Nonempty R] [Nonempty C] (A : R → C → ℝ) (g : ℝ → ℝ)
    (hg : Continuous g) (anti : Antitone g) :
    ∃ (p : R → ℝ) (q : C → ℝ), IsStrategy p ∧ IsStrategy q ∧
      (∀ i, rowPay A q i + g (p i) ≤ baseline A p q + ∑ l, p l*g (p l)) ∧
      (∀ j, baseline A p q + g (q j) ≤ colPay A p j + ∑ l, q l*g (q l)) := by
  classical
  let K := stdSimplex ℝ R ×ˢ stdSimplex ℝ C
  have nonempty : K.Nonempty := ⟨(unitWeight (Classical.arbitrary R),unitWeight (Classical.arbitrary C)),
    unit_strat _,unit_strat _⟩
  have cont (y : Pairs R C) : ContinuousOn (fun z => field A g z y) K := by
    simp only [field,form_eval,rowPay,colPay]; fun_prop
  have mono (z : Pairs R C) (_ : z∈K) (w : Pairs R C) (_ : w∈K) :
      0≤(field A g z z-field A g z w)+(field A g w w-field A g w z) := by
    simp only [field_eval]
    linarith [bonus_monotone g anti z.1 w.1,bonus_monotone g anti z.2 w.2]
  obtain ⟨x,hx,vi⟩ := compact_monotone_variational nonempty ((isCompact_stdSimplex _).prod (isCompact_stdSimplex _))
    ((convex_stdSimplex ℝ R).prod (convex_stdSimplex ℝ C)) (field A g) cont mono
  refine ⟨x.1,x.2,hx.1,hx.2,?_,?_⟩
  · intro i
    have h := vi (unitWeight i,x.2) ⟨unit_strat _,hx.2⟩
    have uu : baseline A (unitWeight i) x.2=rowPay A x.2 i := by simp [baseline,unitWeight,ite_mul]
    have u : bonus g x.1 (unitWeight i) = g (x.1 i) := by simp [bonus,unitWeight,ite_mul]
    simp only [field_eval,uu,u] at h
    unfold bonus at h; linarith
  · intro j
    have h := vi (x.1,unitWeight j) ⟨hx.1,unit_strat _⟩
    have uu : baseline A x.1 (unitWeight j) = colPay A x.1 j := by
      rw [baseline,expectedPay_comm]; simp [unitWeight,mul_ite]
    have u : bonus g x.2 (unitWeight j) = g (x.2 j) := by simp [bonus,unitWeight,ite_mul]
    simp only [field_eval,uu,u] at h
    unfold bonus at h; linarith

private def clipped (b c t : ℝ) := c*sqrt (1/(max b t)-1)

private theorem clipped_continuous {b : ℝ} (hb : 0<b) (c : ℝ) : Continuous (clipped b c) := by
  unfold clipped; fun_prop (disch := intro t; exact (hb.trans_le (le_max_left _ _)).ne')

private theorem clipped_antitone {b c : ℝ} (hb : 0<b) (hc : 0≤c) : Antitone (clipped b c) := by
  intro t u hu
  apply mul_le_mul_of_nonneg_left _ hc
  apply sqrt_le_sqrt
  apply sub_le_sub_right
  exact one_div_le_one_div_of_le (hb.trans_le (le_max_left _ _)) (max_le_max_left _ hu)

private theorem clipped_average {b c : ℝ} (hc : 0≤c) (p : I → ℝ)
    (hp : IsStrategy p) : (∑ i, p i*clipped b c (p i)) ≤ c*sqrt (Fintype.card I-1 : ℝ) := by
  have one (i : I) : p i≤1 := by
    rw [←hp.2]; exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  have term i : p i*clipped b c (p i) ≤ c*(sqrt (p i)*sqrt (1-p i)) := by
    by_cases hi : p i=0
    · simp [hi]
    have pos := (hp.1 i).lt_of_ne' hi
    have h := sqrt_le_sqrt (sub_le_sub_right (one_div_le_one_div_of_le pos (le_max_right b (p i))) 1)
    have id1 : p i * sqrt (1/p i-1) = sqrt (p i)*sqrt (1-p i) := by
      have nn : 0≤1/p i-1 := sub_nonneg.mpr ((one_le_div pos).mpr (one i))
      have hsq : (p i*sqrt (1/p i-1))^2 = (sqrt (p i)*sqrt (1-p i))^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt nn,Real.sq_sqrt (hp.1 i),Real.sq_sqrt (sub_nonneg.mpr (one i))]
        field_simp; ring
      nlinarith [mul_nonneg (hp.1 i) (sqrt_nonneg (1/p i-1)),
        mul_nonneg (sqrt_nonneg (p i)) (sqrt_nonneg (1-p i))]
    unfold clipped; rw [mul_left_comm,←id1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h pos.le) hc
  apply (Finset.sum_le_sum (fun i _ => term i)).trans
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  have cb := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => sqrt (p i)) (fun i => sqrt (1-p i))
  simp_rw [Real.sq_sqrt (hp.1 _),Real.sq_sqrt (sub_nonneg.mpr (one _))] at cb
  rw [Finset.sum_sub_distrib,hp.2,one_mul] at cb
  apply le_sqrt_of_sq_le
  simpa using cb

private theorem fixed_intercepts (a k D : ℝ) (ha : 0<a) (hk : 0<k) (hD : 0≤D) :
    ∃ b : ℝ, 0<b ∧ clipped b (a/sqrt k) b > D := by
  let c := a/sqrt k
  have hc : 0<c := div_pos ha (sqrt_pos.mpr hk)
  let v := (D+1)/c
  have vpos : 0<v := div_pos (by linarith) hc
  let b := 1/(1+v^2)
  have bp : 0<b := by dsimp [b]; positivity
  refine ⟨b,bp,?_⟩
  change D < clipped b c b
  rw [clipped,max_self,show 1/b-1=v^2 by dsimp [b]; simp]
  rw [sqrt_sq (by exact vpos.le)]
  change D<c*((D+1)/c)
  field_simp

private theorem absolute_bound (A : R → C → ℝ) {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) :
    let B := ∑ a:R×C, |A a.1 a.2|
    (∀ i, |rowPay A q i|≤B) ∧ (∀ j, |colPay A p j|≤B) ∧ |baseline A p q|≤B := by
  let B := ∑ a:R×C, |A a.1 a.2|
  have entry i j : |A i j|≤B := Finset.single_le_sum (fun a _ => abs_nonneg (A a.1 a.2)) (Finset.mem_univ (i,j))
  have r i : |rowPay A q i|≤B := calc
    _ ≤ ∑ j, |A i j*q j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, B*q j := Finset.sum_le_sum fun j _ => by
      rw [abs_mul,abs_of_nonneg (hq.1 j)]; exact mul_le_mul_of_nonneg_right (entry i j) (hq.1 j)
    _ = _ := by rw [←Finset.mul_sum,hq.2,mul_one]
  have c j : |colPay A p j|≤B := calc
    _ ≤ ∑ i, |p i*A i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i*B := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hp.1 i)]; exact mul_le_mul_of_nonneg_left (entry i j) (hp.1 i)
    _ = _ := by rw [←Finset.sum_mul,hp.2,one_mul]
  refine ⟨r,c,?_⟩
  calc
    _ ≤ ∑ i, |p i*rowPay A q i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i*B := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hp.1 i)]; exact mul_le_mul_of_nonneg_left (r i) (hp.1 i)
    _ = _ := by rw [←Finset.sum_mul,hp.2,one_mul]

private theorem coordinate_ratio {ε k D b s t : ℝ} (he : 0<ε) (hk : 0<k)
    (hb : 0<b) (cut : D<clipped b (ε/sqrt k) b) (bound : s≤D)
    (bonus_le : clipped b (ε/sqrt k) t ≤ s) :
    0<t ∧ (t<1 → 0<s) ∧ (t<1 → (1/s)^2*(1/t-1) ≤ k/ε^2) := by
  have large : b<t := by
    by_contra! h
    have eq : clipped b (ε/sqrt k) t = clipped b (ε/sqrt k) b := by simp [clipped,max_eq_left h]
    linarith [eq]
  have tp := hb.trans large
  have price := div_pos he (sqrt_pos.mpr hk)
  have low : (ε/sqrt k)*sqrt (1/t-1) ≤ s := by simpa [clipped,max_eq_right large.le] using bonus_le
  have sp (ht : t<1) : 0<s := (mul_pos price (sqrt_pos.mpr
    (sub_pos.mpr ((one_lt_div tp).mpr ht)))).trans_le low
  refine ⟨tp,sp,?_⟩
  intro ht
  have sq := pow_le_pow_left₀ (mul_nonneg price.le (sqrt_nonneg _)) low 2
  rw [mul_pow,div_pow,sq_sqrt hk.le,sq_sqrt (sub_nonneg.mpr ((one_le_div tp).mpr ht.le))] at sq
  have sq' : (1/t-1)*ε^2 ≤ k*s^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hk] at sq; linarith
  rw [div_pow,one_pow,one_div_mul_eq_div]
  exact (div_le_div_iff₀ (sq_pos_of_pos (sp ht)) (sq_pos_of_pos he)).mpr sq'

/-- Every matrix has an actual strict candidate whose product design attains the
dimension-only worst-case upper bound. The two-player regularized equilibrium
is obtained from finite minimax and compactness. -/
theorem universal_product_design [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C]
    (A : R → C → ℝ) {ε : ℝ} (he : 0<ε) (η : ℝ)
    (nontrivial : 0<max ((Fintype.card R:ℝ)-1) ((Fintype.card C:ℝ)-1)) :
    ∃ x : StrictAnswer A ε, fixedDesignTime η x ≤
      ENNReal.ofReal (2*η^2*max ((Fintype.card R:ℝ)-1) ((Fintype.card C:ℝ)-1)/ε^2) := by
  let k := max ((Fintype.card R:ℝ)-1) ((Fintype.card C:ℝ)-1)
  have hk : 0<k := nontrivial
  let B := ∑ z:R×C, |A z.1 z.2|
  have Bpos : 0≤B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let D := ε+2*B
  have Dpos : 0≤D := by dsimp [D]; linarith
  obtain ⟨b,hb,hbound⟩ := fixed_intercepts ε k D he hk Dpos
  let c := ε/sqrt k
  let g := clipped b c
  have cp : 0<c := div_pos he (sqrt_pos.mpr hk)
  obtain ⟨p,q,hp,hq,hr,hc⟩ := monotone_bonus_strategy A g (clipped_continuous hb c) (clipped_antitone hb cp.le)
  have scalar (u : ℝ) (hu : u≤k) : c*sqrt u ≤ ε := calc
    _ ≤ c*sqrt k := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) cp.le
    _ = ε := div_mul_cancel₀ ε (sqrt_pos.mpr hk).ne'
  have avgR : (∑ i, p i*g (p i))≤ε := (clipped_average cp.le p hp).trans (scalar _ (le_max_left _ _))
  have avgC : (∑ j, q j*g (q j))≤ε := (clipped_average cp.le q hq).trans (scalar _ (le_max_right _ _))
  obtain ⟨absR,absC,absB⟩ := absolute_bound A hp hq
  have r (i : R) := coordinate_ratio he hk hb hbound
    (show rowSlack A ε p q i≤D by dsimp [rowSlack,D]; linarith [(abs_le.mp (absR i)).1,(abs_le.mp absB).2])
    (show g (p i) ≤ rowSlack A ε p q i by unfold rowSlack; linarith [hr i])
  have c' (j : C) := coordinate_ratio he hk hb hbound
    (show colSlack A ε p q j≤D by dsimp [colSlack,D]; linarith [(abs_le.mp (absC j)).2,(abs_le.mp absB).1])
    (show g (q j) ≤ colSlack A ε p q j by unfold colSlack; linarith [hc j])
  let x : StrictAnswer A ε := ⟨p,q,hp,hq,fun i => (r i).2.1,fun j => (c' j).2.1⟩
  refine ⟨x,?_⟩
  rw [mul_div_assoc]
  apply product_design_time_upper x η (fun i => (r i).1) (fun j => (c' j).1)
  · intro i
    change (if p i<1 then 1/rowSlack A ε p q i else 0)^2*(1/p i-1) ≤ k/ε^2
    split
    · exact (r i).2.2 ‹_›
    · simp [div_nonneg hk.le (sq_nonneg ε)]
  · intro j
    change (if q j<1 then 1/colSlack A ε p q j else 0)^2*(1/q j-1) ≤ k/ε^2
    split
    · exact (c' j).2.2 ‹_›
    · simp [div_nonneg hk.le (sq_nonneg ε)]

theorem universal_design_characteristic [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C]
    (A : R → C → ℝ) {ε : ℝ} (he : 0<ε) (η : ℝ) :
    designCharacteristic A ε η ≤
      ENNReal.ofReal (2*η^2*max ((Fintype.card R:ℝ)-1) ((Fintype.card C:ℝ)-1)/ε^2) := by
  by_cases h : 0<max ((Fintype.card R:ℝ)-1) ((Fintype.card C:ℝ)-1)
  · obtain ⟨x,hx⟩ := universal_product_design A he η h
    exact (iInf_le _ x).trans hx
  · have both := max_le_iff.mp (le_of_not_gt h)
    have h1 : Fintype.card R ≤ 1 := by exact_mod_cast (show (Fintype.card R:ℝ)≤1 by linarith [both.1])
    have h2 : Fintype.card C ≤ 1 := by exact_mod_cast (show (Fintype.card C:ℝ)≤1 by linarith [both.2])
    haveI : Subsingleton R := Fintype.card_le_one_iff_subsingleton.mp h1
    haveI : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp h2
    let i := Classical.arbitrary R
    let j := Classical.arbitrary C
    have eq : A = fun _ _ => A i j := by
      funext u v; rw [Subsingleton.elim u i,Subsingleton.elim v j]
    exact (congrArg (fun B => designCharacteristic B ε η) eq).le.trans
      (constant_design_characteristic R C (A i j) η he).le

/-- The global worst case is exact, attained at every constant payoff matrix. -/
theorem worst_design_characteristic (R C : Type*) [Fintype R] [Fintype C]
    [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C] {ε : ℝ} (he : 0<ε) (η : ℝ) :
    (⨆ A : R → C → ℝ, designCharacteristic A ε η) =
      ENNReal.ofReal (2*η^2*max ((Fintype.card R:ℝ)-1) ((Fintype.card C:ℝ)-1)/ε^2) := by
  apply le_antisymm (iSup_le fun A => universal_design_characteristic A he η)
  rw [←constant_design_characteristic R C (0:ℝ) η he]
  exact le_iSup (fun A : R → C → ℝ => designCharacteristic A ε η) (fun _ _ => 0)

end
end GameUniqueness.EquilibriumCertificates
