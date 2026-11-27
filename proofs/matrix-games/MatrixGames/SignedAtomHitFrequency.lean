import MatrixGames.AtomicDegreeConcentration

open MeasureTheory Set Finset Classical
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge

/-- A noncentral point and its reflected point share the atomic part of
the scalar projection equally. One active coordinate suffices. -/
theorem signed_atom_le_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (q : Fin (n+1) → ℝ)
    (j : Fin (n+1)) (hj : q j ≠ 0) (v : ℝ) (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin (n+1) => μ).real {r | rowDot r q = v} ≤ (atomMass μ).toReal/2 := by
  let R := Fin (n+1) → ℝ
  let P := Measure.pi fun _ : Fin (n+1) => μ
  let E := fun t : ℝ => {r : R | rowDot r q = t}
  have hm (t) : MeasurableSet (E t) :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul measurable_const)
      measurable_const
  have negP : MeasurePreserving (fun r : R => -r) P P :=
    BandLaw.preserve_coordinates μ (fun _ x => -x) (fun _ => sym)
  have eqn : (fun r : R => -r) ⁻¹' E v = E (-v) := by
    ext r
    change (∑ k, -(r k)*q k) = v ↔ (∑ k, r k*q k) = -v
    simp only [neg_mul,Finset.sum_neg_distrib,neg_eq_iff_eq_neg]
  have same : P.real (E (-v)) = P.real (E v) := by
    rw [←eqn,Measure.real,negP.measure_preimage (hm _).nullMeasurableSet]
    rfl
  have dis : Disjoint (E v) (E (-v)) := by
    apply Set.disjoint_left.mpr
    intro r h₁ h₂
    exact hv (by change rowDot r q = v at h₁; change rowDot r q = -v at h₂; linarith)
  have aeHit (t : ℝ) : ∀ᵐ r ∂P, rowDot r q = t → r j ∈ atomSet μ := by
    rw [ae_iff]
    simpa only [_root_.not_imp] using diffuse_hit_null μ q t j hj
  have co : P (E v ∪ E (-v)) ≤ P ((fun r : R => r j) ⁻¹' atomSet μ) := by
    apply measure_mono_ae
    filter_upwards [aeHit v,aeHit (-v)] with r h₁ h₂
    exact fun h => h.elim h₁ h₂
  rw [(column_marginal μ j).measure_preimage (atomSet_countable μ).measurableSet.nullMeasurableSet] at co
  have H := ENNReal.toReal_mono (measure_ne_top μ (atomSet μ)) co
  change P.real (E v ∪ E (-v)) ≤ (atomMass μ).toReal at H
  rw [measureReal_union dis (hm _),same] at H
  linarith

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R]

def frequent (ν : Measure (C → ℝ)) (I : Finset R) (J : Finset C) (T : Finset R)
    (H : Set (((C → ℝ) × ℝ) × (C → ℝ))) (d b : ℝ) : Set (R → C → ℝ) :=
  {A | ν.real {r | (pack (I,J) A,r) ∈ H} ≤ d ∧
    b*T.card ≤ ((T.filter (fun i => (pack (I,J) A,A i) ∈ H)).card:ℝ)}

/-- Uniform conditional Chernoff bound for genuinely held-out rows measured
against a basis selected on a disjoint row set. -/
theorem frequent_bound (d b : ℝ) (hd : 0 ≤ d) (hb : d < b) :
    ∃ c > 0, ∀ (R C : Type) [Fintype R] [Fintype C] [DecidableEq R]
    (ν : Measure (C → ℝ)) [IsProbabilityMeasure ν]
    (I : Finset R) (J : Finset C) (T : Finset R) (_ : Disjoint I T)
    (H : Set (((C → ℝ) × ℝ) × (C → ℝ))), MeasurableSet H →
    (Measure.pi fun _ : R => ν) (frequent ν I J T H d b) ≤ ENNReal.ofReal (Real.exp (-c*T.card)) := by
  obtain ⟨c,hc,hbin⟩ := marked_chernoff d b hd hb
  refine ⟨c,hc,?_⟩
  intro R C _ _ _ ν _ I J T hdis H hm
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : R => C → ℝ) (fun i => i ∈ T)
  let X := T → (C → ℝ)
  let Y := {i : R // i ∉ T} → (C → ℝ)
  let L : Measure X := Measure.pi fun _ => ν
  let M : Measure Y := Measure.pi fun _ => ν
  letI : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  letI : IsProbabilityMeasure L := by dsimp [L]; infer_instance
  let F := frequent ν I J T H d b
  let D := e.symm ⁻¹' F
  have hmPack : Measurable (pack (I,J) : (R → C → ℝ) → _) :=
    pack_meas (I,J) id (fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i))
  have hmF : MeasurableSet F := by
    apply MeasurableSet.inter
    · exact measurableSet_le (ENNReal.measurable_toReal.comp ((measurable_measure_prodMk_left hm).comp hmPack))
        measurable_const
    · change MeasurableSet {A : R → C → ℝ | b*T.card ≤ ((T.filter (fun i => (pack (I,J) A,A i) ∈ H)).card:ℝ)}
      apply measurableSet_le (f := fun _ : R → C → ℝ => b*T.card) measurable_const
      apply (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
      simp_rw [Finset.card_filter]
      apply Finset.measurable_sum
      intro i _
      exact Measurable.ite ((hmPack.prodMk (measurable_pi_apply i)) hm) measurable_const measurable_const
  have hmD : MeasurableSet D := e.symm.measurable hmF
  have pres : MeasurePreserving e (Measure.pi fun _ : R => ν) (L.prod M) := by
    dsimp only [e,L,M]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : R => ν) (fun i => i ∈ T) using 1
    congr 2
    apply Subsingleton.elim
  have bound (y : Y) : L ((fun x : X => (x,y)) ⁻¹' D) ≤ ENNReal.ofReal (Real.exp (-c*T.card)) := by
    let B := e.symm (0,y)
    let w := pack (I,J) B
    let S := Prod.mk w ⁻¹' H
    have mS : MeasurableSet S := hm.preimage (measurable_const.prodMk measurable_id)
    have fixed (x : X) : pack (I,J) (e.symm (x,y)) = w := by
      apply pack_eq
      intro i hi j _
      have ht : i ∉ T := fun h => Finset.disjoint_left.mp hdis hi h
      have h₁ := congrFun (congrArg Prod.snd (e.apply_symm_apply (x,y))) ⟨i,ht⟩
      have h₂ := congrFun (congrArg Prod.snd (e.apply_symm_apply ((0:X),y))) ⟨i,ht⟩
      exact congrFun (h₁.trans h₂.symm) j
    by_cases hp : ν.real S ≤ d
    · let E := {x : X | b*T.card ≤ ((univ.filter (fun i : T => x i ∈ S)).card:ℝ)}
      have incl : (fun x : X => (x,y)) ⁻¹' D ⊆ E := by
        intro x hx
        have hh := hx.2
        rw [fixed] at hh
        have hcard : (T.filter (fun i => (w,e.symm (x,y) i) ∈ H)).card =
            (univ.filter (fun i : T => x i ∈ S)).card := by
          rw [Finset.card_filter,Finset.card_filter,←Finset.sum_attach T,Finset.attach_eq_univ]
          apply sum_congr rfl
          intro i _
          have h₁ := congrFun (congrArg Prod.fst (e.apply_symm_apply (x,y))) i
          change e.symm (x,y) i.val = x i at h₁
          rw [h₁]
          rfl
        rwa [hcard] at hh
      apply (measure_mono incl).trans
      rw [←ENNReal.ofReal_toReal (measure_ne_top L E)]
      exact ENNReal.ofReal_le_ofReal (by simpa [E,L,Fintype.card_coe] using hbin (C → ℝ) ν S mS hp T)
    · have hz : (fun x : X => (x,y)) ⁻¹' D = ∅ := by
        exact Set.not_nonempty_iff_eq_empty.mp fun ⟨x,hx⟩ => hp (by simpa only [S,←fixed x] using hx.1)
      simp [hz]
  have he : e ⁻¹' D = F := by ext A; simp [D]
  change (Measure.pi fun _ : R => ν) F ≤ _
  rw [←he,pres.measure_preimage hmD.nullMeasurableSet,Measure.prod_apply_symm hmD]
  exact (lintegral_mono bound).trans (by simp)

end GameUniqueness.AtomicBridge
