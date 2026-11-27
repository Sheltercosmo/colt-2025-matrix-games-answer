import MatrixGames.AtomicSupportTransfer
import MatrixGames.MixedLawSupportVariance

namespace GameUniqueness.SurplusSupportVariance
open Filter Set Real MeasureTheory ProbabilityTheory ActualDeletion ActualSupport Selector
  BoundedSmoothing PerturbedSupportEnvelope FluctuationMoments
open scoped Topology

def fixedSurplus (μ : Measure ℝ) := ∃ D : ℕ, ∃ C>0, ∃ c>0, ∀ n : ℕ,
  (law μ (n+1) (n+1)).real (good (n+1) D)ᶜ ≤ C*exp (-c*(n+1:ℕ))

theorem of_eventually (μ : Measure ℝ) [IsProbabilityMeasure μ] (D : ℕ) (C c : ℝ) (hC : 0<C) (hc : 0<c)
    (base : ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real (good (n+1) D)ᶜ ≤ C*exp (-c*(n+1:ℕ))) :
    fixedSurplus μ := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp base
  refine ⟨D,C+exp (c*(M+1:ℕ)),by positivity,c,hc,fun n => ?_⟩
  by_cases hm : M≤n
  · exact (hM n hm).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le)
  apply (measureReal_le_one (μ:=law μ (n+1) (n+1))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (exp_pos _).le)
  rw [←exp_add,one_le_exp_iff]
  have h : ((n+1:ℕ):ℝ)≤(M+1:ℕ) := by exact_mod_cast (show n+1≤M+1 by omega)
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

theorem small_of_fixed (μ : Measure ℝ) [IsProbabilityMeasure μ] (H : fixedSurplus μ) : AtomicSupportTransfer.smallSurplus μ := by
  obtain ⟨D,C,hC,c,hc,rare⟩ := H
  intro θ ht
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have rise : Tendsto (fun n : ℕ => sqrt (n+1:ℕ)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using (tendsto_rpow_atTop (by norm_num : 0<1/(2:ℝ))).comp grow
  have vanish := (tendsto_exp_neg_atTop_nhds_zero.comp (grow.const_mul_atTop hc)).const_mul C
  apply squeeze_zero' (.of_forall fun n => measureReal_nonneg) _ (by simpa [Function.comp_def,neg_mul] using vanish)
  filter_upwards [(rise.const_mul_atTop ht).eventually_ge_atTop (D:ℝ)] with n h
  have d := Nat.le_floor h
  apply (measureReal_mono _).trans (show (law μ (n+1) (n+1)).real (good (n+1) D)ᶜ ≤ _ by
    simpa [neg_mul] using rare n)
  apply compl_subset_compl.mpr
  intro A ⟨r,f⟩
  exact ⟨fun p hp => (r p hp).trans (Nat.add_le_add_left d _),fun q hq => (f q hq).trans (Nat.add_le_add_left d _)⟩

theorem shifted_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n D : ℕ) {t : ℝ} (ht : 0<t) :
    (law μ (n+1) (n+1)).real {z | t + 2*(D:ℝ)/sqrt ((n+1:ℕ)/8:ℝ) < |stdSupport z|} ≤
      (law μ (n+1) (n+1)).real (good (n+1) D)ᶜ+(4*exp (1/4))*exp (-(1/128)*t^2) := by
  let N := n+1
  let I := Fin N × Fin N
  let P := source μ I
  letI : IsProbabilityMeasure P := ⟨by simp [P,source,Measure.pi_univ]⟩
  let Iid := law μ N N
  let s := sqrt ((N:ℝ)/8)
  let V (u : ℝ) := {z : Flat N N | u < |stdSupport z|}
  have hm (u) : MeasurableSet (V u) := measurableSet_lt measurable_const (measurable_stdSupport _).abs
  let a := fun k : ℕ => ((k+1:ℕ):ℝ)⁻¹
  have lim : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ap (k) : 0<a k := by dsimp [a]; positivity
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨k,hk⟩ := (coupled μ (N:=N) D a ap lim he).exists
  let ν := smooth μ (a k)
  haveI : NoAtoms ν := noAtoms μ (ap k).ne'
  let E := {z : I → ℝ×ℝ | discrepant D (original z) (perturbed (a k) z)}
  have hs : 0<s := sqrt_pos.mpr (by positivity)
  have cover : original ⁻¹' (V (t+2*D/s)) ⊆ E ∪ perturbed (a k) ⁻¹' V t := by
    intro z hz
    by_cases ex : z∈E
    · exact Or.inl ex
    let A := readBoard (original z)
    let B := readBoard (perturbed (a k) z)
    have occurs : SupportRange.occurs (original z) (K A) := ⟨_,_,_,(optimal A).1,(optimal A).2,Or.inl rfl⟩
    have err : |(K B:ℝ)-K A|≤2*D := le_of_not_gt (fun h => ex ⟨_,occurs,h⟩)
    have d : |stdSupport (perturbed (a k) z)-stdSupport (original z)| ≤ 2*D/s := by
      change |((K B-N/2)/s)-((K A-N/2)/s)| ≤ 2*D/s
      rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hs]
      exact div_le_div_of_nonneg_right err hs.le
    have g := abs_sub_le (stdSupport (original z)) (stdSupport (perturbed (a k) z)) 0
    rw [sub_zero,sub_zero,abs_sub_comm (stdSupport (original z))] at g
    change t+2*D/s < |stdSupport (original z)| at hz
    exact Or.inr (by change t < |stdSupport (perturbed (a k) z)|; linarith)
  have rb := (measureReal_mono (μ:=P) cover).trans (measureReal_union_le _ _)
  have pl : P.real (original ⁻¹' V (t+2*D/s)) = Iid.real (V (t+2*D/s)) :=
    congrArg ENNReal.toReal ((original_pres μ I).measure_preimage (hm _).nullMeasurableSet)
  have pr : P.real (perturbed (a k) ⁻¹' V t) = (law ν N N).real (V t) :=
    congrArg ENNReal.toReal ((perturbed_pres μ I _).measure_preimage (hm _).nullMeasurableSet)
  rw [pl,pr] at rb
  have sm := support_tail ν (symmetric μ sym _) N (Nat.succ_pos n) t ht
  change P.real E ≤ Iid.real (good N D)ᶜ+ε at hk
  change (law ν N N).real (V t) ≤ _ at sm
  change Iid.real (V (t+2*D/s)) ≤ Iid.real _ + _ + ε
  linarith only [rb,hk,sm]


theorem gaussian_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (H : fixedSurplus μ) :
    ∃ B>0, ∃ r>0, ∀ n : ℕ, ∀ t>0, (law μ (n+1) (n+1)).real {z | t < |stdSupport z|} ≤ B*exp (-r*t^2) := by
  obtain ⟨D,C,hC,c,hc,rare⟩ := H
  let r := min (c/2) (1/512)
  let U := 12*(D:ℝ)+1
  let L := 4*exp (1/4)
  let B := C+L+exp (r*U^2)
  have hr : 0<r := lt_min (half_pos hc) (by norm_num)
  have hL : 0<L := by dsimp [L]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  refine ⟨B,hB,r,hr,fun n t ht => ?_⟩
  let N := n+1
  let P := law μ N N
  let S := {z : Flat N N | t < |stdSupport z|}
  change P.real S≤_
  by_cases lo : t≤U
  · have x := pow_le_pow_left₀ ht.le lo 2
    have v : 1≤exp (r*U^2)*exp (-r*t^2) := by
      rw [←exp_add,one_le_exp_iff]; linarith only [mul_le_mul_of_nonneg_left x hr.le]
    exact (measureReal_le_one (μ:=P)).trans (v.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hC.le hL.le)) (exp_pos _).le))
  by_cases non : S.Nonempty
  · obtain ⟨z,hz⟩ := non
    have dim := (pow_le_pow_left₀ ht.le (le_of_lt hz) 2).trans (MixedSupportMoments.max_deviation (Nat.succ_pos n) z)
    have nn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by dsimp [N]; omega)
    have s : 1/3≤sqrt ((N:ℝ)/8) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [nn])
    have shift : 2*(D:ℝ)/sqrt ((N:ℝ)/8) ≤ 6*D := by
      apply (div_le_iff₀ (sqrt_pos.mpr (by positivity))).mpr
      nlinarith only [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg D)]
    have cover : S ⊆ {z : Flat N N | t/2+2*(D:ℝ)/sqrt ((N:ℝ)/8) < |stdSupport z|} := by
      intro y hy
      change t < |stdSupport y| at hy
      dsimp only [U] at lo
      change t/2+_ < _
      linarith
    have res := (measureReal_mono (μ:=P) cover).trans (shifted_tail μ sym n D (half_pos ht))
    have e : exp (-c*N) ≤ exp (-r*t^2) := by
      apply exp_le_exp.mpr
      have p := mul_le_mul_of_nonneg_right (min_le_left (c/2) (1/512:ℝ)) (sq_nonneg t)
      change t^2≤2*(N:ℝ) at dim
      nlinarith only [p,mul_le_mul_of_nonneg_left dim hc.le]
    have f : exp (-(1/128)*(t/2)^2) ≤ exp (-r*t^2) := by
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right (min_le_right (c/2) (1/512:ℝ)) (sq_nonneg t)]
    have bd := (rare n).trans (mul_le_mul_of_nonneg_left e hC.le)
    have sb := mul_le_mul_of_nonneg_left f hL.le
    exact (res.trans (add_le_add bd sb)).trans ((add_mul C L _).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le))
  · rw [Set.not_nonempty_iff_eq_empty.mp non,measureReal_empty]; positivity

theorem variance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ, x^2 ∂μ)=σ^2) (H : fixedSurplus μ) :
    Tendsto (fun n : ℕ => ProbabilityTheory.variance (fun z : Flat (n+1) (n+1) => (K (readBoard z):ℝ))
      (law μ (n+1) (n+1))/(n+1:ℕ)) atTop (𝓝 (1/8)) := by
  obtain ⟨B,hB,r,hr,tail⟩ := gaussian_tail μ sym H
  have joint := AtomicSupportTransfer.actual_joint_of_surplus μ sym h₂ σ hσ var (small_of_fixed μ H)
  have ht := support_moments_of_fourth μ _ (fun n => fourth_of_tail μ _ hB.le hr (tail n))
    (support_weak_of_joint μ σ joint)
  exact variance_of_moments μ ht.1 ht.2

end GameUniqueness.SurplusSupportVariance
