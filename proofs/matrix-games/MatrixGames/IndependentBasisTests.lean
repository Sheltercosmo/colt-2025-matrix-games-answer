import MatrixGames.VertexCertificateProbability

/-! Test a basis against an arbitrary disjoint set of fresh rows.
The test probability is computed after the defining rows are exposed. -/
namespace GameUniqueness.BasisTests
open MeasureTheory Set
open scoped ENNReal
variable {R C : Type*} [Fintype R] [Fintype C]

theorem recover {A : R → C → ℝ} {v : ℝ} {p : R → ℝ} {q : C → ℝ}
    (hp : RowOptimalAt A v p) (hq : IsVertex (ColOptimalAt A v) q) :
    ∃ I, I ⊆ tightRows A v q ∧ I.card = (support q).card ∧ pack (I,support q) A = (q,v) := by
  classical
  obtain ⟨I,h,hI,hfind⟩ := optimal_vertex_is_candidate hp hq
  refine ⟨I,hI,h,?_⟩
  simp only [pack,dif_pos h,hfind,Option.elim_some,Option.elim_none,Prod.mk.injEq,and_true]
  funext j
  split_ifs with hj
  · rfl
  · apply le_antisymm (hq.1.1.1 j)
    exact le_of_not_gt fun hj' => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩)

def tests (ν : Measure (C → ℝ)) (I : Finset R) (J : Finset C) (T : Finset R)
    (hit : Set (((C → ℝ) × ℝ) × (C → ℝ))) (θ : ℝ≥0∞) : Set (R → C → ℝ) :=
  {A | ν {r | (pack (I,J) A,r) ∈ hit} ≤ θ ∧ ∀ i ∈ T, (pack (I,J) A,A i) ∈ hit}

theorem test_bound (ν : Measure (C → ℝ)) [IsProbabilityMeasure ν]
    (I : Finset R) (J : Finset C) (T : Finset R) (hdis : Disjoint I T)
    (hit : Set (((C → ℝ) × ℝ) × (C → ℝ))) (hm : MeasurableSet hit) (θ : ℝ≥0∞) :
    (Measure.pi fun _ : R => ν) (tests ν I J T hit θ) ≤ θ^T.card := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : R => C → ℝ) (fun i => i ∈ T)
  let X := T → (C → ℝ)
  let Y := {i : R // i ∉ T} → (C → ℝ)
  let L : Measure X := Measure.pi fun _ => ν
  let M : Measure Y := Measure.pi fun _ => ν
  letI : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  letI : IsProbabilityMeasure L := by dsimp [L]; infer_instance
  let H := tests ν I J T hit θ
  let D := e.symm ⁻¹' H
  have hmPack : Measurable (pack (I,J) : (R → C → ℝ) → _) :=
    pack_meas (I,J) id (fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i))
  have hmH : MeasurableSet H := by
    apply MeasurableSet.inter
    · exact measurableSet_le ((measurable_measure_prodMk_left hm).comp hmPack) measurable_const
    · change MeasurableSet {A | ∀ i ∈ T, (pack (I,J) A,A i) ∈ hit}
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (hmPack.prodMk (measurable_pi_apply i)) hm
  have hmD : MeasurableSet D := e.symm.measurable hmH
  have pres : MeasurePreserving e (Measure.pi fun _ : R => ν) (L.prod M) := by
    dsimp only [e,L,M]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : R => ν) (fun i => i ∈ T) using 1
    congr 2
    apply Subsingleton.elim
  have bound (y : Y) : L ((fun x : X => (x,y)) ⁻¹' D) ≤ θ^T.card := by
    let B := e.symm (0,y)
    let w := pack (I,J) B
    have fixed (x : X) : pack (I,J) (e.symm (x,y)) = w := by
      apply pack_eq
      intro i hi j _
      have ht : i ∉ T := fun h => Finset.disjoint_left.mp hdis hi h
      have h₁ := congrFun (congrArg Prod.snd (e.apply_symm_apply (x,y))) ⟨i,ht⟩
      have h₂ := congrFun (congrArg Prod.snd (e.apply_symm_apply ((0:X),y))) ⟨i,ht⟩
      exact congrFun (h₁.trans h₂.symm) j
    by_cases hp : ν {r | (w,r) ∈ hit} ≤ θ
    · apply (measure_mono (t := Set.univ.pi (fun _ : T => {r | (w,r) ∈ hit})) ?_).trans
      · rw [Measure.pi_pi]
        simpa using pow_le_pow_left' hp T.card
      · intro x hx i _
        have hh := hx.2 i.val i.property
        rw [fixed] at hh
        have h₁ := congrFun (congrArg Prod.fst (e.apply_symm_apply (x,y))) i
        change (e.symm (x,y)) i.val = x i at h₁
        change (w,x i) ∈ hit
        rwa [←h₁]
    · have hz : (fun x : X => (x,y)) ⁻¹' D = ∅ := by
        apply Set.eq_empty_iff_forall_not_mem.mpr
        intro x hx
        exact hp (by simpa only [←fixed x] using hx.1)
      simp [hz]
  have he : e ⁻¹' D = H := by ext A; simp [D]
  change (Measure.pi fun _ : R => ν) H ≤ _
  rw [←he,pres.measure_preimage hmD.nullMeasurableSet,Measure.prod_apply_symm hmD]
  exact (lintegral_mono bound).trans (by simp)

end GameUniqueness.BasisTests
