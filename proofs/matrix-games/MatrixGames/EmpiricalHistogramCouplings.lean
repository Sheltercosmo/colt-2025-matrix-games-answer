import MatrixGames.GaussianAuxiliaryDirections
import Mathlib.MeasureTheory.Measure.Sub

/-! Constructing couplings from a finite matched part. This construction
works with empirical indices, so equal sample values need no tie-breaking. -/
namespace GameUniqueness.EmpiricalCoupling
open MeasureTheory Set Real Filter
open scoped ENNReal Topology BigOperators
noncomputable section
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Complete a subprobability coupling by taking the independent product of
the two remaining marginals with the correct common mass. -/
theorem complete (α : Measure A) (β : Measure B) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (Q : Measure (A × B)) [IsFiniteMeasure Q]
    (h₁ : Q.map Prod.fst ≤ α) (h₂ : Q.map Prod.snd ≤ β) (hq : Q univ < 1) :
    ∃ P : Measure (A × B), IsProbabilityMeasure P ∧ P.map Prod.fst = α ∧
      P.map Prod.snd = β ∧ Q ≤ P ∧ (P-Q) univ = 1-Q univ := by
  let R := α-Q.map Prod.fst
  let S := β-Q.map Prod.snd
  let r := 1-Q univ
  have hr : r ≠ 0 := ne_of_gt (tsub_pos_of_lt hq)
  have hr' : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hR : R univ = r := by simp [R,r,Measure.sub_apply MeasurableSet.univ h₁,
    Measure.map_apply measurable_fst MeasurableSet.univ]
  have hS : S univ = r := by simp [S,r,Measure.sub_apply MeasurableSet.univ h₂,
    Measure.map_apply measurable_snd MeasurableSet.univ]
  let P := r⁻¹ • R.prod S + Q
  have pf : P.map Prod.fst = α := by
    dsimp only [P]
    rw [Measure.map_add _ _ measurable_fst,Measure.map_smul,Measure.map_fst_prod,hS,smul_smul,
      ENNReal.inv_mul_cancel hr hr',one_smul]
    exact Measure.sub_add_cancel_of_le h₁
  have ps : P.map Prod.snd = β := by
    dsimp only [P]
    rw [Measure.map_add _ _ measurable_snd,Measure.map_smul,Measure.map_snd_prod,hR,smul_smul,
      ENNReal.inv_mul_cancel hr hr',one_smul]
    exact Measure.sub_add_cancel_of_le h₂
  have hP : P univ = 1 := by
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using congrArg (fun m : Measure A => m univ) pf
  have leP : Q ≤ P := Measure.le_add_left le_rfl
  exact ⟨P,⟨hP⟩,pf,ps,leP,by rw [Measure.sub_apply MeasurableSet.univ leP,hP]⟩

variable {K : Type*} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]

private theorem pieces (α : Measure A) (f : A → K) (hf : Measurable f) :
    Measure.sum (fun k => α.restrict (f ⁻¹' {k})) = α := by
  have hd : Pairwise (fun j k => Disjoint (f ⁻¹' {j}) (f ⁻¹' {k})) := by
    intro j k h
    exact Disjoint.preimage f (Set.disjoint_singleton.mpr h)
  rw [←Measure.restrict_iUnion hd (fun k => hf (measurableSet_singleton k))]
  simp only [←Set.preimage_iUnion,Set.iUnion_of_singleton,Set.preimage_univ,Measure.restrict_univ]

/-- A fixed fraction of two finite histograms can be coupled with exactly
matching labels if the scaled first histogram is dominated by the second.
Only this one-sided frequency condition is needed. -/
theorem match_histogram (α : Measure A) (β : Measure B) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (f : A → K) (g : B → K) (hf : Measurable f) (hg : Measurable g)
    {c : ℝ≥0∞} (hc : 0 < c) (hc' : c < 1)
    (freq : ∀ k, c*α (f ⁻¹' {k}) ≤ β (g ⁻¹' {k})) :
    ∃ P : Measure (A × B), IsProbabilityMeasure P ∧ P.map Prod.fst = α ∧
      P.map Prod.snd = β ∧ P {z | f z.1 ≠ g z.2} ≤ 1-c := by
  let F := fun k => α.restrict (f ⁻¹' {k})
  let G := fun k => β.restrict (g ⁻¹' {k})
  let w := fun k => if G k univ = 0 then 0 else c/G k univ
  let Q := Measure.sum fun k => w k • (F k).prod (G k)
  have hfq k : c * F k univ ≤ G k univ := by simpa [F,G] using freq k
  have left (k : K) : (w k * G k univ) • F k = c • F k := by
    by_cases hz : G k univ = 0
    · have h0 : F k univ = 0 := (mul_eq_zero.mp (nonpos_iff_eq_zero.mp
        ((hfq k).trans_eq hz))).resolve_left hc.ne'
      simp [Measure.measure_univ_eq_zero.mp h0]
    · simp [w,hz,ENNReal.div_mul_cancel hz (measure_ne_top _ _)]
  have right (k : K) : (w k * F k univ) • G k ≤ G k := by
    have h : w k * F k univ ≤ 1 := by
      by_cases hz : G k univ = 0
      · simp [w,hz]
      · simp only [w,if_neg hz]
        rw [show c/G k univ*F k univ = (c*F k univ)/G k univ by
          simp only [div_eq_mul_inv]; ac_rfl]
        exact (ENNReal.div_le_iff hz (measure_ne_top _ _)).mpr
          (by simpa using hfq k)
    intro s
    simpa only [Measure.smul_apply,smul_eq_mul,one_mul] using mul_le_mul_right' h (G k s)
  have ql : Q.map Prod.fst = c • α := by
    rw [show Q = _ from rfl,Measure.map_sum measurable_fst.aemeasurable]
    simp_rw [Measure.map_smul,Measure.map_fst_prod,smul_smul,left]
    rw [Measure.sum_fintype,←Finset.smul_sum,←Measure.sum_fintype,pieces α f hf]
  have qr : Q.map Prod.snd ≤ β := by
    rw [show Q = _ from rfl,Measure.map_sum measurable_snd.aemeasurable]
    simp_rw [Measure.map_smul,Measure.map_snd_prod,smul_smul]
    rw [←pieces β g hg]
    rw [Measure.sum_fintype,Measure.sum_fintype]
    intro s
    simp only [Measure.finset_sum_apply]
    exact Finset.sum_le_sum fun k _ => right k s
  have hm : Q univ = c := by
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,
      Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] using
      congrArg (fun m : Measure A => m univ) ql
  haveI : IsFiniteMeasure Q := ⟨hm.trans_lt (hc'.trans (by simp))⟩
  have hfst : Q.map Prod.fst ≤ α := by
    rw [ql]
    intro s
    simpa only [Measure.smul_apply,smul_eq_mul,one_mul] using mul_le_mul_right' hc'.le (α s)
  obtain ⟨P,hP,pf,pg,leP,rem⟩ := complete α β Q hfst qr (hm.trans_lt hc')
  refine ⟨P,hP,pf,pg,?_⟩
  let D := {z : A × B | f z.1 ≠ g z.2}
  have zero (k : K) : ((F k).prod (G k)) D = 0 := by
    have part : (F k).prod (G k) = (α.prod β).restrict ((f ⁻¹' {k}) ×ˢ (g ⁻¹' {k})) :=
      Measure.prod_restrict _ _
    rw [part,Measure.restrict_apply' ((hf (measurableSet_singleton k)).prod (hg (measurableSet_singleton k)))]
    have e : D ∩ (f ⁻¹' {k}) ×ˢ (g ⁻¹' {k}) = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      rintro z ⟨h,h₁,h₂⟩
      exact h ((show f z.1 = k from h₁).trans (show g z.2 = k from h₂).symm)
    rw [e,measure_empty]
  have qD : Q D = 0 := by simp [Q,Measure.sum_apply_of_countable,Measure.smul_apply,zero]
  change P D ≤ _
  calc
    P D = (P-Q) D := by
      conv_lhs => rw [←Measure.sub_add_cancel_of_le leP]
      simp [Measure.add_apply,qD]
    _ ≤ (P-Q) univ := measure_mono (subset_univ D)
    _ = _ := rem.trans (by rw [hm])

/-- Squared transport cost controlled by two one-variable quantization
errors and the unmatched histogram mass. The coupling returns the original
marginals exactly, including atoms in either marginal. -/
theorem quantized_cost (α : Measure A) (β : Measure B) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (f : A → K) (g : B → K) (hf : Measurable f) (hg : Measurable g) (v : K → ℝ)
    (X : A → ℝ) (Y : B → ℝ) (mx : Measurable X) (my : Measurable Y)
    (ix : Integrable (fun x => (X x-v (f x))^2) α)
    (iy : Integrable (fun y => (Y y-v (g y))^2) β)
    {M : ℝ} (hm : ∀ k, |v k| ≤ M) {c : ℝ≥0∞} (hc : 0 < c) (hc' : c < 1)
    (freq : ∀ k, c*α (f ⁻¹' {k}) ≤ β (g ⁻¹' {k})) :
    ∃ P : Measure (A × B), IsProbabilityMeasure P ∧ P.map Prod.fst = α ∧ P.map Prod.snd = β ∧
      (∫ z, (X z.1-Y z.2)^2 ∂P) ≤ 3*((∫ x, (X x-v (f x))^2 ∂α) +
        (∫ y, (Y y-v (g y))^2 ∂β) + 4*M^2*(1-c.toReal)) := by
  obtain ⟨P,hP,pf,pg,miss⟩ := match_histogram α β f g hf hg hc hc' freq
  letI := hP
  let D := {z : A × B | f z.1 ≠ g z.2}
  have hd : MeasurableSet D := by
    have hD : Dᶜ = ⋃ k, ((f ⁻¹' {k}) ×ˢ (g ⁻¹' {k})) := by
      ext z
      simp [D,eq_comm]
    apply MeasurableSet.of_compl
    rw [hD]
    exact MeasurableSet.iUnion fun k => (hf (measurableSet_singleton k)).prod (hg (measurableSet_singleton k))
  let U := fun z : A × B => (X z.1-v (f z.1))^2
  let V := fun z : A × B => (Y z.2-v (g z.2))^2
  let E := D.indicator (fun _ => 4*M^2)
  have hfst : MeasurePreserving Prod.fst P α := ⟨measurable_fst,pf⟩
  have hsnd : MeasurePreserving Prod.snd P β := ⟨measurable_snd,pg⟩
  have ui : Integrable U P := (hfst.integrable_comp ix.aestronglyMeasurable).2 ix
  have vi : Integrable V P := (hsnd.integrable_comp iy.aestronglyMeasurable).2 iy
  have ei : Integrable E P := (integrable_const _).indicator hd
  have bound (z : A × B) : (X z.1-Y z.2)^2 ≤ 3*(U z+V z+E z) := by
    have es : (v (f z.1)-v (g z.2))^2 ≤ E z := by
      by_cases h : f z.1 = g z.2
      · rw [h,sub_self,zero_pow (by decide : 2 ≠ 0)]
        simp [E,D,h]
      · rw [show E z = 4*M^2 from indicator_of_mem h _]
        have b := (abs_sub _ _).trans (add_le_add (hm (f z.1)) (hm (g z.2)))
        have hm' : 0 ≤ M := (abs_nonneg _).trans (hm (f z.1))
        nlinarith only [sq_abs (v (f z.1)-v (g z.2)),mul_nonneg (sub_nonneg.mpr b)
          (add_nonneg (abs_nonneg (v (f z.1)-v (g z.2))) (add_nonneg hm' hm'))]
    dsimp [U,V]
    nlinarith only [es,sq_nonneg (X z.1-v (f z.1)-(v (f z.1)-v (g z.2))),
      sq_nonneg (X z.1-v (f z.1)-(v (g z.2)-Y z.2)),
      sq_nonneg (v (f z.1)-v (g z.2)-(v (g z.2)-Y z.2))]
  have hi := ((ui.add vi).add ei).const_mul 3
  have hj : Integrable (fun z : A × B => (X z.1-Y z.2)^2) P :=
    hi.mono' (((mx.comp measurable_fst).sub (my.comp measurable_snd)).pow_const 2).aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs,abs_sq] using bound z)
  have ex : ∫ z, U z ∂P = ∫ x, (X x-v (f x))^2 ∂α := by
    rw [←pf,integral_map measurable_fst.aemeasurable (by
      rw [pf]; exact ix.aestronglyMeasurable)]
  have ey : ∫ z, V z ∂P = ∫ y, (Y y-v (g y))^2 ∂β := by
    rw [←pg,integral_map measurable_snd.aemeasurable (by
      rw [pg]; exact iy.aestronglyMeasurable)]
  have ed : ∫ z, E z ∂P = 4*M^2*P.real D := by
    rw [show E = _ from rfl,integral_indicator_const _ hd,smul_eq_mul,mul_comm]
  have hmD : P.real D ≤ 1-c.toReal := by
    simpa [measureReal_def,ENNReal.toReal_sub_of_le hc'.le ENNReal.one_ne_top] using
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) miss
  refine ⟨P,hP,pf,pg,(integral_mono hj hi bound).trans ?_⟩
  rw [integral_const_mul,integral_add' (ui.add vi) ei,integral_add' ui vi,ex,ey,ed]
  gcongr

end
end GameUniqueness.EmpiricalCoupling
