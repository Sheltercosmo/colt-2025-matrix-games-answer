import MatrixGames.GaussianColumnConcentration
import MatrixGames.GaussianRowConcentration

/-! The auxiliary finite minmax has a positive expected sqrt(n) gain on
all separated positive unit candidates in the original Gaussian game. -/
namespace GameUniqueness.GaussianAuxiliaryGain
open MeasureTheory ProbabilityTheory Real GaussianCopy GaussianColumnEvent GaussianBridge
open Residual SmoothMinimax Set Filter Finset
open scoped BigOperators Topology

private theorem length_le_one {I : Type*} [Fintype I] {v : I → ℝ} (h : energy v≤1) :
    length₂ v≤1 := (Real.sqrt_le_sqrt h).trans_eq (by norm_num)

private theorem net_witness {N : ℕ} (Np : 0<(N:ℝ)) {D t a : ℝ} (hd : 0<D) (ht : 0<t)
    (ha : 0<a) (hat : a<t) (g : Fin N → ℝ) (h : ℝ)
    (clip : t*sqrt N ≤ length₂ (fun i => Shape.clip D (g i))) (norm : length₂ g≤4*sqrt N)
    (pen : (a-t)*sqrt N ≤ h) {J : Type*} (y : J → Fin N → ℝ) (unit : ∀ j, energy (y j) ≤ 1)
    (cover : ∀ v : Fin N → ℝ, energy v=1 → (∀ k,0≤v k ∧ v k≤(D/t)/sqrt N) →
      ∃ j, length₂ (v-y j)≤a/8) :
    ∃ j, (a/2)*sqrt N ≤ dot (y j) g + length₂ (y j)*h := by
  have sn := sqrt_pos.2 Np
  obtain ⟨v,vu,cap,score⟩ := clipped_witness g hd.le ((mul_pos ht sn).trans_le clip)
  obtain ⟨j,jc⟩ := cover v vu (fun i => ⟨(cap i).1, (cap i).2.trans (by
    rw [div_div]
    exact div_le_div_of_nonneg_left hd.le (mul_pos ht sn) clip)⟩)
  use j
  have err := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (v-y j) g
  change dot (v-y j) g ≤ length₂ (v-y j)*length₂ g at err
  have sub : dot (v-y j) g = dot v g - dot (y j) g := by simp [dot,sub_mul,Finset.sum_sub_distrib]
  rw [sub] at err
  have e := err.trans (mul_le_mul jc norm (sqrt_nonneg _) (by positivity))
  have ph : (a-t)*sqrt N ≤ length₂ (y j)*h := by
    rcases le_total h 0 with hh|hh
    · have hn := mul_le_mul_of_nonpos_right (length_le_one (unit j)) hh
      simpa using pen.trans (by simpa using hn)
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hat.le) sn.le).trans (mul_nonneg (sqrt_nonneg _) hh)
  nlinarith only [e,ph,score,clip]

theorem finite_gain {ε : ℝ} (he : 0<ε) (he' : ε≤2) :
    ∃ L ρ m : ℝ, 0<L ∧ 0<ρ ∧ 0<m ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
        (w : I → Fin (n+1) → ℝ) (y : J → Fin (n+1) → ℝ),
        (∀ i, (∀ k,0≤w i k) ∧ energy (w i)=1 ∧ separated n ε (w i)) →
        (∀ j, energy (y j)≤1) → (∃ j, y j=0) →
        (∀ v : Fin (n+1) → ℝ, energy v=1 → (∀ k,0≤v k ∧ v k≤L/sqrt (n+1:ℕ)) →
          ∃ j,length₂ (v-y j)≤ρ) →
        m*sqrt (n+1:ℕ) ≤ ∫ z, finiteMinMax (fun i j => dot (y j) (fun k => z (Sum.inl k)) +
          length₂ (y j)*dot (fun k => z (Sum.inr k)) (w i)) ∂board (Fin (n+1) ⊕ Fin (n+1)) := by
  classical
  let k := sqrt (1/2)
  let t := k-k*ε^2/64
  let a := k*ε^2/16
  have C := constants he he'
  change 0<t ∧ t<k ∧ 0<a ∧ a<t at C
  obtain ⟨D,dp,rows⟩ := GaussianRowEvent.row_prob C.1 C.2.1
  have cols := column_prob he he'
  have pr : ∀ᶠ n : ℕ in atTop, 3/4 ≤ (board (Fin (n+1))).real (good n ε a t) :=
    cols.eventually_const_le (by norm_num)
  refine ⟨D/t,a/8,a/4,div_pos dp C.1,by positivity,by positivity,?_⟩
  filter_upwards [rows,pr] with n hr hc
  intro I J _ _ _ _ w y wx yu yz cover
  let N := n+1
  let B := board (Fin N)
  let P := board (Fin N ⊕ Fin N)
  let row := {z : Fin N → ℝ | t*sqrt N ≤ length₂ (fun i => Shape.clip D (z i)) ∧ length₂ z≤4*sqrt N}
  let col := good n ε a t
  have mr : MeasurableSet row := by
    have l : Measurable (fun z : Fin N → ℝ => length₂ (fun i => Shape.clip D (z i))) := by
      unfold length₂ energy Shape.clip; fun_prop
    have u : Measurable (length₂ : (Fin N → ℝ) → ℝ) := by unfold length₂ energy; fun_prop
    exact (measurableSet_le (measurable_const (a := t*sqrt N)) l).inter
      (measurableSet_le u (measurable_const (a := 4*sqrt N)))
  have mc : MeasurableSet col := (good_closed n ε a t).measurableSet
  let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N => ℝ)
  have mp : MeasurePreserving split P (B.prod B) := measurePreserving_sumPiEquivProdPi (fun _ => γ)
  let E := split ⁻¹' (row ×ˢ col)
  have me : MeasurableSet E := (mr.prod mc).preimage mp.measurable
  have prob : 1/2 ≤ P.real E := by
    have q := congrArg ENNReal.toReal (mp.measure_preimage (mr.prod mc).nullMeasurableSet)
    change P.real E = (B.prod B).real (row ×ˢ col) at q
    rw [q,measureReal_prod_prod]
    change 3/4 ≤ B.real row at hr
    change 3/4 ≤ B.real col at hc
    linarith only [mul_le_mul hr hc (by norm_num : (0:ℝ) ≤ 3/4) (measureReal_nonneg)]
  let X := fun (z : Fin N ⊕ Fin N → ℝ) (i : I) (j : J) => dot (y j) (fun l => z (.inl l)) +
    length₂ (y j)*dot (fun l => z (.inr l)) (w i)
  have mx : Measurable X := by unfold X dot; fun_prop
  have sig (i : Fin N ⊕ Fin N) : Integrable (fun z : Fin N ⊕ Fin N → ℝ => z i) P :=
    (Gordon.gamma_three.comp_measurePreserving (iid_coordinate γ i)).integrable (by norm_num)
  have hi (i j) : Integrable (fun z => X z i j) P :=
    (integrable_finset_sum _ (fun l _ => (sig (.inl l)).const_mul (y j l))).add
      ((integrable_finset_sum _ (fun l _ => (sig (.inr l)).mul_const (w i l))).const_mul _)
  have integ : Integrable (fun z => finiteMinMax (X z)) P := by
    apply (show Integrable (fun z => Gordon.size (X z)) P from
      integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hi i j).abs).mono'
      (Gordon.minmax_continuous.measurable.comp mx).aestronglyMeasurable
    apply ae_of_all; intro z
    obtain ⟨i,_,ei⟩ := exists_mem_eq_inf' univ_nonempty (fun i => Finset.univ.sup' univ_nonempty (X z i))
    obtain ⟨j,_,ej⟩ := exists_mem_eq_sup' univ_nonempty (X z i)
    change |finiteMinMax (X z)| ≤ _
    rw [show finiteMinMax (X z) = X z i j from ei.trans ej]
    exact Gordon.coord_le_size _ _ _
  let gain := (a/2)*sqrt N
  have pos : 0≤gain := mul_nonneg (by linarith [C.2.2.1]) (sqrt_nonneg _)
  have lower (z) : E.indicator (fun _ => gain) z ≤ finiteMinMax (X z) := by
    apply Finset.le_inf'; intro i _
    by_cases ez : z∈E
    · rw [indicator_of_mem ez]
      obtain ⟨rg,cg⟩ := ez
      have pen := cg (w i) (wx i).1 (wx i).2.1 (wx i).2.2
      obtain ⟨j,bnd⟩ := net_witness (N := N) (by dsimp [N]; positivity) dp C.1 C.2.2.1 C.2.2.2
        _ _ rg.1 rg.2 pen y yu cover
      exact bnd.trans (le_sup' (X z i) (mem_univ j))
    · rw [indicator_of_not_mem ez]
      obtain ⟨j,zero⟩ := yz
      have sc : X z i j=0 := by simp [X,zero,dot,length₂,energy]
      exact sc.symm.le.trans (le_sup' (X z i) (mem_univ j))
  have val := integral_mono ((integrable_const gain).indicator me) integ lower
  rw [integral_indicator_const _ me,smul_eq_mul] at val
  change (a/4)*sqrt N ≤ ∫ z, finiteMinMax (X z) ∂P
  apply le_trans _ val
  have h := mul_le_mul_of_nonneg_right prob pos
  dsimp only [gain] at h ⊢
  linarith
end GameUniqueness.GaussianAuxiliaryGain
