import MatrixGames.MaskedGaussianColumnConcentration
import MatrixGames.UpwardDualDirectionNet
import MatrixGames.GordonScalarRemoval
import MatrixGames.LightEntryReplacement

namespace GameUniqueness.HeavyAuxiliaryGain
open MeasureTheory ProbabilityTheory Real GaussianCopy GaussianBridge GaussianColumnEvent Residual
open SmoothMinimax Filter Set Finset
open scoped NNReal BigOperators Topology

abbrev Space {N : ℕ} (H : Finset (Fin N)) :=
  (Fin N × ↥H → ℝ) × (Fin N ⊕ ↥Hᶜ → ℝ)
noncomputable abbrev law (μ : Measure ℝ) {N : ℕ} (H : Finset (Fin N)) :=
  (LightReplacement.law (Fin N × ↥H) μ).prod (board (Fin N ⊕ ↥Hᶜ))

noncomputable def rows {N : ℕ} (H : Finset (Fin N)) (z : Space H) (w : Fin N → ℝ) (i : Fin N) :=
  length₂ (fun j : ↥Hᶜ => w j)*z.2 (.inl i) + ∑ j : ↥H, z.1 (i,j)*w j

def Cut (μ : Measure ℝ) (t D : ℝ) : Prop := ∀ᶠ n : ℕ in atTop,
  ∀ H : Finset (Fin (n+1)), (H.card:ℝ)≤((n+1:ℕ):ℝ)^(4/5:ℝ) →
    (law μ H).real {z | ∃ x, energy x=1 ∧
      length₂ (fun i => Shape.clip D (rows H z x i)) ≤ t*sqrt (n+1:ℕ)} ≤ 1/4

def GridGains (μ : Measure ℝ) (ε L K m : ℝ) : Prop := ∀ᶠ n : ℕ in atTop,
  ∃ Y : Finset (Fin (n+1) → ℝ), (0 : Fin (n+1) → ℝ)∈Y ∧ (Y.card:ℝ)≤K^(n+1) ∧
    (∀ y∈Y, energy y≤1 ∧ ∀ k,0≤y k ∧ y k≤L/sqrt (n+1:ℕ)) ∧
    ∀ H : Finset (Fin (n+1)), (H.card:ℝ)≤((n+1:ℕ):ℝ)^(4/5:ℝ) →
    ∀ (I : Type) [Fintype I] [Nonempty I] (w : I → Fin (n+1) → ℝ),
      (∀ i, (∀ j,0≤w i j) ∧ energy (w i)=1 ∧ separated n ε (w i)) →
      ∀ (hne : Nonempty ↥Y), letI := hne
        m*sqrt (n+1:ℕ) ≤ ∫ z : Space H, finiteMinMax (fun i (j : Y) =>
          dot j.val (rows H z (w i)) + length₂ j.val*dot (fun l : ↥Hᶜ => z.2 (.inr l))
            (fun l : ↥Hᶜ => w i l)) ∂law μ H

/-- All constants after the fixed row cutoff are explicit. In particular
the expected margin is independent of that cutoff and of the entry law. -/
theorem fixed_cut (μ : Measure ℝ) [IsProbabilityMeasure μ] (im : Integrable id μ)
    {ε : ℝ} (he : 0<ε) (he' : ε≤2) {D : ℝ} (hd : 0<D) :
    let k := sqrt (1/2); let t := k-k*ε^2/64; let a := k*ε^2/16
    let η := a/(2*t); let B := D/t
    Cut μ t D → GridGains μ ε (B+η) ((⌈B/η⌉₊+1:ℕ):ℝ) (a/4) := by
  classical
  intro k t a η B cut
  have C := constants he he'
  change 0<t ∧ t<k ∧ 0<a ∧ a<t at C
  have ep : 0<η := div_pos C.2.2.1 (by linarith [C.1])
  have bp : 0<B := div_pos hd C.1
  have fall : t-a/2 ≤ t/(1+η) := by
    apply (le_div_iff₀ (by linarith : 0<1+η)).2
    have e : η*(2*t)=a := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) C.1.ne')
    calc
      _ = t + (η*(2*t)-a)/2 - a*η/2 := by ring
      _ ≤ t := by rw [e]; nlinarith only [mul_nonneg C.2.2.1.le ep.le]
  filter_upwards [cut,GaussianMaskedColumn.masked_column_prob he he'] with n rc cc
  let N := n+1
  have np : 0<(N:ℝ) := by dsimp [N]; positivity
  have sn := sqrt_pos.2 np
  obtain ⟨Y,zero,card,bds,grid⟩ := UpwardDualNet.exists_net N (Nat.succ_pos n) bp ep
  refine ⟨Y,zero,by exact_mod_cast card,bds,?_⟩
  intro H hH I _ _ w wx inst
  letI := inst
  let P := law μ H
  letI : IsProbabilityMeasure P := ⟨by
    dsimp only [P,law]
    rw [←Set.univ_prod_univ,Measure.prod_prod]
    simp [LightReplacement.law,board,Measure.pi_univ]⟩
  let col := GaussianMaskedColumn.col H ε a t
  let bad := {z : Space H | ∃ x, energy x=1 ∧ length₂ (fun i => Shape.clip D (rows H z x i)) ≤ t*sqrt N}
  let pull := fun z : Space H => fun j : ↥Hᶜ => z.2 (.inr j)
  let score := fun (z : Space H) i (j : Y) => dot j.val (rows H z (w i)) +
    length₂ j.val*dot (pull z) (fun l : ↥Hᶜ => w i l)
  let gain := (a/2)*sqrt N
  let E := {z : Space H | gain ≤ finiteMinMax (score z)}
  have msc : Measurable score := by unfold score pull rows dot; fun_prop
  have mE : MeasurableSet E := measurableSet_le (measurable_const (a := gain)) (Gordon.minmax_continuous.measurable.comp msc)
  have mc : MeasurableSet col := (GaussianMaskedColumn.col_closed H ε a t).measurableSet
  have fst : MeasurePreserving Prod.fst P (LightReplacement.law (Fin N×↥H) μ) := ⟨measurable_fst,by simp [P,law,N]⟩
  have snd : MeasurePreserving Prod.snd P (board (Fin N ⊕ ↥Hᶜ)) := ⟨measurable_snd,by simp [P,law,N]⟩
  have right : MeasurePreserving pull P (board ↥Hᶜ) := by
    have sr : MeasurePreserving Prod.snd ((board (Fin N)).prod (board ↥Hᶜ)) (board ↥Hᶜ) := ⟨measurable_snd,by simp⟩
    exact (sr.comp (measurePreserving_sumPiEquivProdPi (fun _ : Fin N ⊕ ↥Hᶜ => γ))).comp snd
  have inside (z : Space H) (rb : z∉bad) (cb : pull z∈col) : z∈E := by
    change gain ≤ finiteMinMax (score z)
    apply Finset.le_inf'; intro i _
    let Z := rows H z (w i)
    let l := length₂ (fun i => Shape.clip D (Z i))
    have lo : t*sqrt N ≤ l := le_of_not_ge fun h => rb ⟨w i,(wx i).2.1,h⟩
    obtain ⟨v,vu,cap,vs⟩ := clipped_witness Z hd.le ((mul_pos C.1 sn).trans_le lo)
    have bound (j) : 0≤v j ∧ v j≤B/sqrt N := ⟨(cap j).1,(cap j).2.trans (by
      dsimp only [B]; rw [div_div]; exact div_le_div_of_nonneg_left hd.le (mul_pos C.1 sn) lo)⟩
    obtain ⟨y,hy,ys⟩ := grid v Z vu bound
    have lower := (mul_le_mul_of_nonneg_right fall sn.le).trans
      (show t/(1+η)*sqrt N ≤ dot y Z from (by
        rw [div_mul_eq_mul_div]
        exact (div_le_div_of_nonneg_right (lo.trans vs) (by linarith)).trans ys))
    have pen := cb (w i) (wx i).1 (wx i).2.1 (wx i).2.2
    let h := dot (pull z) (fun j : ↥Hᶜ => w i j)
    change (a-t)*sqrt N ≤ h at pen
    have yl : length₂ y ≤ 1 := (sqrt_le_sqrt (bds y hy).1).trans_eq (by norm_num)
    have ph : (a-t)*sqrt N ≤ length₂ y*h := by
      rcases le_total h 0 with p|p
      · exact pen.trans (by simpa using mul_le_mul_of_nonpos_right yl p)
      · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr C.2.2.2.le) sn.le).trans (mul_nonneg (sqrt_nonneg _) p)
    apply le_trans _ (Finset.le_sup' (score z i) (mem_univ (⟨y,hy⟩ : Y)))
    change (a/2)*sqrt N ≤ dot y Z + length₂ y*h
    calc
      _ = (t-a/2)*sqrt N + (a-t)*sqrt N := by ring
      _ ≤ _ := add_le_add lower ph
  have incl : Eᶜ ⊆ bad ∪ (pull ⁻¹' colᶜ) := by
    intro z hz; by_cases hb : z∈bad
    · exact Or.inl hb
    · exact Or.inr fun h => hz (inside z hb h)
  have cp : P.real (pull ⁻¹' colᶜ) ≤ 1/4 := by
    rw [show P.real (pull ⁻¹' colᶜ) = (board ↥Hᶜ).real colᶜ from
      congrArg ENNReal.toReal (right.measure_preimage mc.compl.nullMeasurableSet),measureReal_compl mc,measureReal_univ_eq_one]
    linarith only [cc H hH]
  have bpro : P.real bad≤1/4 := rc H hH
  have be := (measureReal_mono (μ := P) incl).trans ((measureReal_union_le _ _).trans (add_le_add bpro cp))
  rw [measureReal_compl mE,measureReal_univ_eq_one] at be
  have pi := fun j : Fin N × ↥H => (((iid_coordinate μ j).comp fst).integrable_comp measurable_id.aestronglyMeasurable).2 im
  have gi := fun j : Fin N ⊕ ↥Hᶜ => (Gordon.gamma_three.comp_measurePreserving ((iid_coordinate γ j).comp snd)).integrable (by norm_num)
  have ints (i j) : Integrable (fun z => score z i j) P := by
    apply Integrable.add
    · apply integrable_finset_sum; intro k _
      exact ((gi (.inl k)).const_mul _ |>.add (integrable_finset_sum _ fun j _ => (pi (k,j)).mul_const _)).const_mul _
    · exact (integrable_finset_sum _ (fun l _ => (gi (.inr l)).mul_const _)).const_mul _
  have nonnegative (z) : 0 ≤ finiteMinMax (score z) := by
    apply Finset.le_inf'; intro i _
    have eqn : score z i ⟨0,zero⟩=0 := by simp [score,dot,length₂,energy]
    exact eqn.symm.le.trans (Finset.le_sup' (score z i) (Finset.mem_univ _))
  have val := integral_mono (μ := P) ((integrable_const gain).indicator mE)
    (GordonGame.integrable_minmax P score msc ints) (fun z => by
      by_cases h : z∈E
      · rw [indicator_of_mem h]; exact h
      · rw [indicator_of_not_mem h]; exact nonnegative z)
  rw [integral_indicator_const _ mE,smul_eq_mul] at val
  apply le_trans _ val
  have pos : 0 ≤ gain := mul_nonneg (by linarith [C.2.2.1]) sn.le
  have hh := mul_le_mul_of_nonneg_right (show 1/2 ≤ P.real E by linarith) pos
  dsimp only [gain] at hh ⊢
  linarith

theorem finite_gain (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ≥0}
    (sym : MeasurePreserving (fun t : ℝ => -t) μ μ) (L₂ : MemLp id 2 μ)
    (cent : ∫ x : ℝ,x ∂μ=0) (var : ∫ x : ℝ,x^2 ∂μ=1) (sg : HasSubgaussianMGF id b μ)
    {ε : ℝ} (he : 0<ε) (he' : ε≤2) :
    ∃ L K m : ℝ, 0<L ∧ 0<K ∧ 0<m ∧ GridGains μ ε L K m := by
  let k := sqrt (1/2)
  let t := k-k*ε^2/64
  let a := k*ε^2/16
  have C := GaussianColumnEvent.constants he he'
  change 0<t ∧ t<k ∧ 0<a ∧ a<t at C
  obtain ⟨D,c,hd,hc,bound⟩ := AuxiliaryRowEnergy.heavy_length μ sym L₂ cent var sg C.1.le C.2.1
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have dc := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (grow.atTop_mul_const hc))
  have frac := (tendsto_inv_atTop_zero.comp grow).const_mul 2
  have vanish : Tendsto (fun n : ℕ => exp (-((n+1:ℕ):ℝ)*c)+2/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,div_eq_mul_inv,mul_zero,add_zero] using dc.add frac
  have cut : Cut μ t D := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually bound,vanish.eventually_le_const (by norm_num : (0:ℝ)<1/4)] with n h p
    exact fun H hH => (h H hH).trans p
  have pos : 0<a/(2*t) := div_pos C.2.2.1 (mul_pos (by norm_num) C.1)
  have ap : 0<a/4 := div_pos C.2.2.1 (by norm_num)
  exact ⟨_,_,_,add_pos (div_pos hd C.1) pos,by positivity,ap,
    fixed_cut μ (L₂.integrable one_le_two) he he' hd cut⟩
end GameUniqueness.HeavyAuxiliaryGain
