import MatrixGames.PositiveSubgameExtensions

open MeasureTheory Set Finset Classical
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge
open OptimalFaceSigns

def positiveInside {N : ℕ} (H : Finset (Fin N)) (G : ℕ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, 0<v ∧ RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    support q ⊆ H ∧ (tightRows A v q).card-(support q).card ≤ G}

def screenMask {N : ℕ} (I K H : Finset (Fin N)) : Set (Fin N → Fin N → ℝ) :=
  {A | screen I K A = H}

theorem screenMask_measurable {N : ℕ} (I K H : Finset (Fin N)) :
    MeasurableSet (screenMask I K H) := by
  have e : screenMask I K H = ⋂ j : Fin N, if j∈H then {A | j∈screen I K A}
      else {A | j∈screen I K A}ᶜ := by
    ext A
    simp only [screenMask,mem_setOf_eq,mem_iInter]
    rw [Finset.ext_iff]
    apply forall_congr'
    intro j
    by_cases hj : j∈H <;> simp [hj]
  rw [e]
  apply MeasurableSet.iInter
  intro j
  split <;> simp [screen_mem_measurable I K j,(screen_mem_measurable I K j).compl]

set_option maxHeartbeats 1000000 in
theorem positive_mask_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {N : ℕ} [NeZero N]
    (I K H : Finset (Fin N)) (G : ℕ) :
    (2:ℝ≥0∞)^(N-H.card)*(iidColumns μ N) (positiveInside H G ∩ screenMask I K H) ≤
      capacity (N-H.card) (G+1)*(iidColumns μ N) (screenMask I K H) := by
  classical
  by_cases hH : H.Nonempty
  case neg =>
    have emp : positiveInside H G = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨A,v,p,q,hv,hp,hq,hs,hg⟩
      have hq0 (j : Fin N) : q j = 0 := by
        apply le_antisymm _ (hq.1.1.1 j)
        exact le_of_not_gt (fun hj => hH ⟨j,hs (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩)
      have hmass := hq.1.1.2
      simp [hq0] at hmass
    simp [emp]
  letI : Nonempty H := hH.to_subtype
  let U := Fin N
  let O := {j : U // j∉H}
  let L := Fintype.card O
  have lc : L = N-H.card := by simp [L,O,U,Fintype.card_subtype_compl]
  let ρ : Fin L ≃ O := (Fintype.equivFin O).symm
  let σ : H ⊕ Fin L ≃ U := (Equiv.sumCongr (Equiv.refl H) ρ).trans (Equiv.sumCompl (fun j:U => j∈H))
  let ν := Measure.pi fun _ : U => μ
  let X := H → U → ℝ
  let Y := Fin L → U → ℝ
  let P := Measure.pi fun _ : H => ν
  let M := Measure.pi fun _ : Fin L => ν
  let B (x : X) (i : U) (j : H) := x j i
  let trans : (U → U → ℝ) ≃ᵐ (U → U → ℝ) :=
    ⟨⟨fun A i j => A j i,fun A i j => A j i,fun _ => rfl,fun _ => rfl⟩,
      by change Measurable (fun (A : U→U→ℝ) i j => A j i); fun_prop,
      by change Measurable (fun (A : U→U→ℝ) i j => A j i); fun_prop⟩
  let e : (X × Y) ≃ᵐ (U → U → ℝ) :=
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : H ⊕ Fin L => U → ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : U => U → ℝ) σ)).trans trans
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  haveI : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure (fun _ : H => ν)
  haveI : IsProbabilityMeasure M := Measure.pi.instIsProbabilityMeasure (fun _ : Fin L => ν)
  have pe : MeasurePreserving e (P.prod M) (iidColumns μ N) :=
    (iidColumns_transpose μ N).comp ((measurePreserving_piCongrLeft (fun _ : U => ν) σ).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : H ⊕ Fin L => ν)))
  have ee (z : X × Y) (i : U) (j : H ⊕ Fin L) :
      e z i (σ j) = OptimalFaceSigns.extend (B z.1) z.2 i j := by
    change (MeasurableEquiv.piCongrLeft (fun _ : U => U → ℝ) σ
      ((MeasurableEquiv.sumPiEquivProdPi _).symm z)) (σ j) i = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    cases j <;> rfl
  let W := e ⁻¹' screenMask I K H
  have wm : MeasurableSet W := (screenMask_measurable I K H).preimage e.measurable
  have keep (t : X) (s : Fin L → Bool) : flip s ⁻¹' (Prod.mk t ⁻¹' W) = Prod.mk t ⁻¹' W := by
    let S (j : U) := Sum.elim (fun _ : H => true) s (σ.symm j)
    ext F
    change (screen I K (e (t,flip s F)) = H) ↔ screen I K (e (t,F)) = H
    have eqn : e (t,flip s F) = (fun i j => if S j then e (t,F) i j else -e (t,F) i j) := by
      funext i j
      obtain ⟨k,rfl⟩ := σ.surjective j
      simp only [ee,S,Equiv.symm_apply_apply]
      cases k with
      | inl k => rfl
      | inr k => cases h : s k <;> simp [OptimalFaceSigns.extend,OptimalFaceSigns.flip,signScalar,h]
    rw [eqn,screen_eq_of_column_signs]
  have cap := positive_extension_outer P B (by dsimp [B,X]; fun_prop) L G (fun _ => ν)
    (fun _ => iid_column_symmetric μ sym) W wm keep
  have sub : e ⁻¹' (positiveInside H G ∩ screenMask I K H) ⊆
      {z : X×Y | z.2 ∈ smallExtension (B z.1) G} ∩ W := by
    rintro z ⟨⟨v,p,q,hv,hp,hq,hs,hg⟩,hw⟩
    have hboard : (fun i j => e z i (σ j)) = OptimalFaceSigns.extend (B z.1) z.2 := funext fun i => funext (ee z i)
    have hh := vertex_pull σ hq
    have ct := counts_pull (e z) v q σ
    rw [hboard] at hh ct
    refine ⟨⟨v,p,q ∘ σ,hv,⟨hp.1,?_⟩,hh,?_,by rwa [ct.1,ct.2]⟩,hw⟩
    · intro j
      simpa only [colPay,ee] using hp.2 (σ j)
    · intro j
      change q (σ (.inr j)) = 0
      apply le_antisymm _ (hq.1.1.1 _)
      exact le_of_not_gt (fun hj => (ρ j).property (hs (mem_filter.mpr ⟨mem_univ _,hj⟩)))
  rw [←lc,←pe.measure_preimage_equiv (positiveInside H G ∩ screenMask I K H),
    ←pe.measure_preimage_equiv (screenMask I K H)]
  exact (mul_le_mul_left' (measure_mono sub) _).trans cap

end GameUniqueness.AtomicBridge
