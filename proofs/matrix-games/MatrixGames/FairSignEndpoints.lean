import MatrixGames.SymmetricEndpointMoments

/-! Exact endpoint probabilities and a finite-dimensional lower bound on strategy
nonuniqueness for fair Bernoulli payoffs. Boards are stored by columns. -/
namespace GameUniqueness.FairSignEndpoints
open MeasureTheory Set Finset SymmetricEndpoint
open scoped ENNReal BigOperators

local instance fair_board_prob (n : ℕ) : IsProbabilityMeasure (iidColumns fairSigns n) := by
  unfold iidColumns
  infer_instance

private theorem upper_pure {n : ℕ} (b : BandLaw.Board n) (le1 : ∀ j i, b j i ≤ 1) (j : Fin n) :
    ColOptimalAt (fun i j => b j i) 1 (pureAction j) := by
  refine ⟨isStrategy_pureAction j, fun i => ?_⟩
  simpa [rowPay,pureAction,mul_ite] using le1 j i

private theorem lower_pure {n : ℕ} (b : BandLaw.Board n) (neg1 : ∀ j i, -1 ≤ b j i) (i : Fin n) :
    RowOptimalAt (fun i j => b j i) (-1) (pureAction i) := by
  refine ⟨isStrategy_pureAction i, fun j => ?_⟩
  simpa [colPay,pureAction,ite_mul] using neg1 j i

theorem value_one_iff {n : ℕ} (hn : 0<n) (b : BandLaw.Board n) (le1 : ∀ j i, b j i ≤ 1) :
    boardValue hn b=1 ↔ ∃ i, ∀ j, b j i=1 := by
  obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn b
  constructor
  · intro hv
    have pos : ∃ i, 0<p i := by
      by_contra! H
      have z (i) := le_antisymm (H i) (hp.1.1 i)
      simpa [z] using hp.1.2
    obtain ⟨i,hi⟩ := pos
    refine ⟨i,fun j => ?_⟩
    have sum0 : ∑ l, p l*(1-b j l) ≤ 0 := by
      simp_rw [mul_sub,mul_one,sum_sub_distrib,hp.1.2]
      have H := hp.2 j
      rw [hv] at H
      exact sub_nonpos.mpr H
    have h := (Finset.single_le_sum (f := fun l => p l*(1-b j l)) (fun l _ =>
      mul_nonneg (hp.1.1 l) (sub_nonneg.mpr (le1 j l))) (mem_univ i)).trans sum0
    by_contra he
    exact (not_le_of_gt (mul_pos hi (sub_pos.mpr (lt_of_le_of_ne (le1 j i) he)))) h
  · rintro ⟨i,hi⟩
    apply le_antisymm (weak_duality hp (upper_pure b le1 i))
    apply weak_duality (p := pureAction i) _ hq
    exact ⟨isStrategy_pureAction i,fun j => by simp [colPay,pureAction,ite_mul,hi]⟩

private theorem bounded_ae (n : ℕ) : ∀ᵐ b ∂iidColumns fairSigns n, ∀ j i, -1 ≤ b j i ∧ b j i ≤ 1 := by
  have base : ∀ᵐ x ∂fairSigns, -1≤x ∧ x≤1 := by
    rw [ae_iff]
    have m : MeasurableSet {x : ℝ | ¬(-1≤x ∧ x≤1)} := (measurableSet_Icc : MeasurableSet (Icc (-1:ℝ) 1)).compl
    norm_num [fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ m]
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => Measure.pi (fun _ : Fin n => fairSigns)) (i := j)).eventually
    ((Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => fairSigns) (i := i)).eventually base)

private theorem top_probability {n : ℕ} (hn : 0<n) :
    (iidColumns fairSigns n).real {b | boardValue hn b=1} = 1-(1-((1:ℝ)/2)^n)^n := by
  let R := Set.univ.pi (fun _ : Fin n => ({1}: Set ℝ))
  let F : Set (BandLaw.Board n) := Set.univ.pi (fun _ : Fin n => Rᶜ)
  let ν := Measure.pi (fun _ : Fin n => fairSigns)
  let P := iidColumns fairSigns n
  have mR : MeasurableSet R := MeasurableSet.univ_pi fun _ => measurableSet_singleton _
  have mF : MeasurableSet F := MeasurableSet.univ_pi fun _ => mR.compl
  have e : {b | boardValue hn b=1} =ᵐ[P] (fun (b : BandLaw.Board n) i j => b j i) ⁻¹' Fᶜ := by
    filter_upwards [bounded_ae n] with b hb
    apply propext
    change boardValue hn b=1 ↔ _
    rw [value_one_iff hn b (fun j i => (hb j i).2)]
    change (∃ i, ∀ j, b j i=1) ↔ ¬(∀ i ∈ (Set.univ : Set (Fin n)), ¬(∀ j ∈ (Set.univ : Set (Fin n)), b j i∈({1}:Set ℝ)))
    simp
  have hR : ν.real R = ((1:ℝ)/2)^n := by
    change ((Measure.pi fun _ : Fin n => fairSigns) (Set.univ.pi _)).toReal = _
    have hμ : fairSigns {(1:ℝ)} = (2:ℝ≥0∞)⁻¹ := by
      norm_num [fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [Measure.pi_pi]; simp [hμ,one_div]
  have hF : P.real F = (1-((1:ℝ)/2)^n)^n := by
    change ((Measure.pi fun _ : Fin n => ν) (Set.univ.pi _)).toReal = _
    rw [Measure.pi_pi]; simp only [prod_const,card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    rw [←measureReal_def,measureReal_compl mR,measureReal_univ_eq_one,hR]
  have mp := iidColumns_transpose fairSigns n
  have eq := measure_congr e
  change P.real _ = _
  rw [measureReal_def,eq,mp.measure_preimage mF.compl.nullMeasurableSet,←measureReal_def,measureReal_compl mF,
    measureReal_univ_eq_one,hF]

theorem endpoint_probability {n : ℕ} (hn : 0<n) :
    (iidColumns fairSigns n).real {b | boardValue hn b=1 ∨ boardValue hn b= -1} =
      2*(1-(1-((1:ℝ)/2)^n)^n) := by
  let P := iidColumns fairSigns n
  let A := {b | boardValue hn b=1}
  let B := {b | boardValue hn b= -1}
  have ma : MeasurableSet A := measurableSet_eq_fun (measurable_boardValue hn) measurable_const
  have mb : MeasurableSet B := measurableSet_eq_fun (measurable_boardValue hn) measurable_const
  have dis : Disjoint A B := Set.disjoint_left.mpr fun b h₁ h₂ =>
    (by change boardValue hn b=1 at h₁; change boardValue hn b= -1 at h₂; linarith)
  have eq : B = RankGame.reflected ⁻¹' A := by
    ext b; change boardValue hn b= -1 ↔ boardValue hn (RankGame.reflected b)=1
    rw [RankGame.reflected_value]; constructor <;> intro h <;> linarith
  have hB : P.real B=P.real A := by
    rw [eq,measureReal_def,(AtomlessValue.reflected_iid fairSigns fairSigns_symmetric n).measure_preimage ma.nullMeasurableSet]
    rfl
  change P.real (A∪B)=_
  rw [measureReal_union dis mb (measure_ne_top (iidColumns fairSigns n) _) (measure_ne_top (iidColumns fairSigns n) _),hB,←two_mul]
  exact congrArg (2*·) (top_probability hn)

theorem nonunique_lower {n : ℕ} (hn : 2≤n) :
    2*(1-(1-((1:ℝ)/2)^n)^n) ≤ (iidColumns fairSigns n).real
      {b | ¬ ∃ v, BothUniqueAt (fun i j => b j i) v} := by
  have hn' : 0<n := by omega
  rw [←endpoint_probability hn']
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [bounded_ae n] with b hb
  intro h
  rintro ⟨v,⟨p,hp,up⟩,⟨q,hq,uq⟩⟩
  obtain ⟨p',q',hp',hq'⟩ := boardValue_spec hn' b
  have ev := saddle_value_unique hp hq hp' hq'
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i≠j := fun e => by have hh : (0:ℕ)=1 := congrArg Fin.val e; omega
  change boardValue hn' b=1 ∨ boardValue hn' b= -1 at h
  rcases h with hv|hv
  · rw [ev,hv] at uq
    have U := upper_pure b (fun k l => (hb k l).2)
    exact hij (pureAction_injective ((uq _ (U i)).trans (uq _ (U j)).symm))
  · rw [ev,hv] at up
    have L := lower_pure b (fun k l => (hb k l).1)
    exact hij (pureAction_injective ((up _ (L i)).trans (up _ (L j)).symm))

end GameUniqueness.FairSignEndpoints
