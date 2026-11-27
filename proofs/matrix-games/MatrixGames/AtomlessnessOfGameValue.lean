import MatrixGames.BinomialSingularityTransform
import MatrixGames.AtomlessGeneralPosition
import MatrixGames.AffineGameValue

namespace GameUniqueness.AtomlessValue
open Set MeasureTheory RankGame TieRates
open scoped BigOperators

theorem iid_atomless_nonsingular (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (n : ℕ) :
    ∀ᵐ b ∂iidColumns μ n, b ∉ singular n := by
  classical
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ) :=
    fun i j => MvPolynomial.X (i,j)
  let u : (Fin n × Fin n) → ℝ := fun ij => (1 : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2
  have hu : (MvPolynomial.eval u).mapMatrix B = 1 := by
    ext i j
    change MvPolynomial.eval u (MvPolynomial.X (i,j)) = _
    simp [u]
  have hn : B.det ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval u) h
    rw [RingHom.map_det,hu,Matrix.det_one,map_zero] at he
    exact one_ne_zero he
  have h := (iidColumns_flatten μ n).quasiMeasurePreserving.ae (ae_eval_ne_zero μ B.det hn)
  filter_upwards [h] with b hb
  rw [RingHom.map_det] at hb
  apply Function.mt _ hb
  intro he
  change Matrix.det (n := Fin n) b = 0 at he
  convert he using 2
  ext i j
  change MvPolynomial.eval (fun u : Fin n × Fin n => b u.1 u.2) (MvPolynomial.X (i,j)) = b i j
  simp

theorem iid_atomless_full_rank (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (n : ℕ) :
    ∀ᵐ b ∂iidColumns μ n, ∀ I J : Finset (Fin n),
      min I.card J.card ≤ (selectedMatrix b I J).rank := by
  apply ae_all_iff.mpr
  intro I
  apply ae_all_iff.mpr
  intro J
  have h := (iid_block μ I J).quasiMeasurePreserving.ae (iid_atomless_nonsingular μ _)
  filter_upwards [h] with b hb
  exact le_of_not_gt (fun hlt => hb (rank_defect_requires_singular b I J hlt))

private theorem zero_rank_lt {n : ℕ} (b : Board n) (I : Finset (Fin n)) (q : Fin n → ℝ)
    (hq : IsStrategy q) (ht : ∀ i ∈ I, rowPay (fun i j => b j i) q i = 0) :
    (selectedMatrix b I (support q)).rank < (support q).card := by
  classical
  let J := support q
  let M := selectedMatrix b I J
  let x := fun j : J => q j.1
  have hout (j : Fin n) (hj : j ∉ J) : q j = 0 := by
    apply le_antisymm _ (hq.1 j)
    exact le_of_not_gt (fun hh => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
  have hk : x ∈ LinearMap.ker M.mulVecLin := by
    apply funext
    intro i
    change (∑ j : J, b j.1 i.1 * q j.1) = 0
    rw [← Finset.sum_subtype J (p := fun j => j ∈ J) (fun _ => Iff.rfl) (fun j => b j i.1 * q j)]
    rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [hout j hj])]
    exact ht i.1 i.2
  have hx : x ≠ 0 := by
    intro hz
    have qz (j : Fin n) : q j = 0 := by
      by_cases hj : j ∈ J
      · exact congrFun hz ⟨j,hj⟩
      · exact hout j hj
    have hh := hq.2
    simp [qz] at hh
  have hd := M.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_coe] at hd
  have hn : Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≠ 0 := by
    intro hzero
    rw [Submodule.finrank_eq_zero.mp hzero] at hk
    exact hx hk
  change Module.finrank ℝ (LinearMap.range M.mulVecLin) < J.card
  omega

theorem iid_atomless_nonzero (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {n : ℕ} (hn : 0 < n) : ∀ᵐ b ∂iidColumns μ n, boardValue hn b ≠ 0 := by
  filter_upwards [iid_atomless_full_rank μ n] with b hfull
  intro hv
  obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn b
  rw [hv] at hp hq
  obtain ⟨hr,hc⟩ := complementary_slackness hp hq
  have hJ := zero_rank_lt b (support p) q hq.1
    (fun i hi => (Finset.mem_filter.mp (hr hi)).2)
  have hI := zero_rank_lt (fun j i => b i j) (support q) p hp.1
    (fun j hj => by
      have h := (Finset.mem_filter.mp (hc hj)).2
      simpa [rowPay,colPay,mul_comm] using h)
  have he : selectedMatrix (fun j i => b i j) (support q) (support p) =
      (selectedMatrix b (support p) (support q)).transpose := rfl
  rw [he,Matrix.rank_transpose] at hI
  exact (not_lt_of_ge (hfull (support p) (support q))) (lt_min hI hJ)

theorem iid_atomless_tie_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {n : ℕ} (hn : 0 < n) : iidColumns μ n {b | boardValue hn b = 0} = 0 := by
  simpa using ae_iff.mp (iid_atomless_nonzero μ hn)

private theorem funMap {n : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
      (ν : Measure α) (ξ : Measure β) [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
      (g : α → β) (hg : MeasurePreserving g ν ξ) :
      MeasurePreserving (fun (x : Fin n → α) i => g (x i))
        (Measure.pi fun _ : Fin n => ν) (Measure.pi fun _ : Fin n => ξ) := by
    have hm : Measurable (fun (x : Fin n → α) i => g (x i)) :=
      measurable_pi_lambda _ (fun i => hg.measurable.comp (measurable_pi_apply i))
    refine ⟨hm,(Measure.pi_eq ?_).symm⟩
    intro s hs
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have he : (fun (x : Fin n → α) i => g (x i)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i => g ⁻¹' s i) := by ext; rfl
    rw [he,Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ => hg.measure_preimage (hs i).nullMeasurableSet

/-- Apply a measure-preserving cell transformation independently at all cells. -/
theorem iid_map_cells (μ η : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (f : ℝ → ℝ) (hf : MeasurePreserving f μ η) (n : ℕ) :
    MeasurePreserving (fun (b : Board n) j i => f (b j i)) (iidColumns μ n) (iidColumns η n) :=
  funMap (n := n) (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => η)
    (fun (x : Fin n → ℝ) i => f (x i)) (funMap μ η f hf)

theorem iid_atomless_value_at (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {n : ℕ} (hn : 0 < n) (t : ℝ) : iidColumns μ n {b | boardValue hn b = t} = 0 := by
  let f := fun x : ℝ => x-t
  have hf : Measurable f := measurable_id.sub measurable_const
  let η := Measure.map f μ
  haveI : IsProbabilityMeasure η := isProbabilityMeasure_map hf.aemeasurable
  haveI : NoAtoms η := by
    constructor
    intro x
    change Measure.map f μ {x} = 0
    rw [Measure.map_apply hf (measurableSet_singleton x)]
    have he : f ⁻¹' {x} = {x+t} := by ext y; change (y-t=x) ↔ y=x+t; constructor <;> intro hh <;> linarith
    simp [he]
  have hF := iid_map_cells μ η f ⟨hf,rfl⟩ n
  apply measure_mono_null (t := {b | boardValue hn (fun j i => f (b j i)) = 0})
  · intro b hb
    change boardValue hn b = t at hb
    simpa [f,sub_eq_add_neg,hb] using boardValue_affine hn b 1 (-t) zero_le_one
  · exact (hF.measure_preimage ((measurable_boardValue hn) (measurableSet_singleton 0)).nullMeasurableSet).trans
      (iid_atomless_tie_zero η hn)

theorem iid_atomless_value_law (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {n : ℕ} (hn : 0 < n) : NoAtoms (Measure.map (boardValue hn) (iidColumns μ n)) := by
  constructor
  intro t
  rw [Measure.map_apply (measurable_boardValue hn) (measurableSet_singleton t)]
  exact iid_atomless_value_at μ hn t

/-- The real-valued game law is reflection invariant for every symmetric iid
square game, including distributions with atoms. -/
theorem reflected_iid (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) :
    MeasurePreserving (reflected (n := n)) (iidColumns μ n) (iidColumns μ n) :=
  (iid_map_cells μ μ _ hsymm n).comp (iidColumns_transpose μ n)

theorem symmetric_positive_prob (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0 < n) :
    (iidColumns μ n).real {b | 0 < boardValue hn b} =
      (1 - (iidColumns μ n).real {b | boardValue hn b = 0}) / 2 := by
  let ν := iidColumns μ n
  haveI : IsProbabilityMeasure ν := by dsimp [ν,iidColumns]; infer_instance
  let P : Set (Board n) := {b | 0 < boardValue hn b}
  let N : Set (Board n) := {b | boardValue hn b < 0}
  let Z : Set (Board n) := {b | boardValue hn b = 0}
  have mp : MeasurableSet P := (measurable_boardValue hn) measurableSet_Ioi
  have mz : MeasurableSet Z := (measurable_boardValue hn) (measurableSet_singleton 0)
  have hpre := (reflected_iid μ hsymm n).measure_preimage mp.nullMeasurableSet
  have he : (reflected (n := n)) ⁻¹' P = N := by ext; simp [P,N,reflected_value]
  rw [he] at hpre
  have hpn : ν.real N = ν.real P := congrArg ENNReal.toReal hpre
  have hpart : Pᶜ = N ∪ Z := by ext; simp [P,N,Z,le_iff_lt_or_eq]
  have hdis : Disjoint N Z := disjoint_left.mpr (fun _ hn hz => (show _ < _ from hn).ne hz)
  have hsum := measureReal_compl (μ := ν) mp
  rw [hpart,measureReal_union hdis mz,measureReal_univ_eq_one] at hsum
  change ν.real P = (1-ν.real Z)/2
  linarith

theorem symmetric_atomless_positive_half (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0 < n) :
    (iidColumns μ n).real {b | 0 < boardValue hn b} = 1/2 := by
  rw [symmetric_positive_prob μ hsymm hn,measureReal_def,iid_atomless_tie_zero μ hn]
  simp

private theorem prod_exception {n : ℕ} {M : Type*} [CommMonoid M] (u : Fin n) (x y : M) :
    (∏ i : Fin n, if i = u then x else y) = x * y^(n-1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin n => if i = u then x else y) (Finset.mem_univ u)]
  simp only [ite_true]
  congr 1
  calc
    _ = ∏ _ ∈ Finset.univ.erase u, y := Finset.prod_congr rfl (fun i hi => if_neg (Finset.mem_erase.mp hi).1)
    _ = _ := by simp

/-- The exact probability of a prescribed pure saddle at a level gives an
explicit lower bound for the size of the atom of the game value there. -/
theorem iid_value_atom_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (a : ℝ) :
    μ {a} * μ (Iic a) ^ (n-1) * μ (Ici a) ^ (n-1) ≤
      iidColumns μ n {b | boardValue hn b = a} := by
  classical
  let u : Fin n := ⟨0, hn⟩
  let sets := fun j i : Fin n =>
    if j = u then (if i = u then ({a} : Set ℝ) else Iic a)
    else (if i = u then Ici a else univ)
  let N := fun j : Fin n => univ.pi (sets j)
  let E := univ.pi N
  let ν := Measure.pi fun _ : Fin n => μ
  have hs : E ⊆ {b | boardValue hn b = a} := by
    intro b hb
    obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn b
    have hr (j) : a ≤ b j u := by
      have h : b j u ∈ sets j u := hb j (mem_univ _) u (mem_univ _)
      by_cases hj : j = u
      · exact (show b j u = a by simpa [sets,hj] using h).ge
      · simpa [sets,hj] using h
    have hc (i) : b u i ≤ a := by
      have h : b u i ∈ sets u i := hb u (mem_univ _) i (mem_univ _)
      by_cases hi : i = u
      · exact (show b u i = a by simpa [sets,hi] using h).le
      · simpa [sets,hi] using h
    apply saddle_value_unique hp hq (p' := pureAction u) (q' := pureAction u)
    · exact ⟨isStrategy_pureAction _,fun j => by simpa [colPay,pureAction,ite_mul] using hr j⟩
    · exact ⟨isStrategy_pureAction _,fun i => by simpa [rowPay,pureAction,mul_ite] using hc i⟩
  have hcol (j : Fin n) : ν (N j) =
      if j = u then μ {a} * μ (Iic a) ^ (n-1) else μ (Ici a) := by
    change (Measure.pi fun _ : Fin n => μ) (univ.pi (sets j)) = _
    rw [Measure.pi_pi]
    by_cases hj : j = u
    · rw [if_pos hj]
      calc
        _ = ∏ i : Fin n, (if i=u then μ {a} else μ (Iic a)) :=
          Finset.prod_congr rfl (fun i _ => by by_cases hi : i=u <;> simp [sets,hj,hi])
        _ = _ := prod_exception u _ _
    · rw [if_neg hj]
      calc
        _ = ∏ i : Fin n, (if i=u then μ (Ici a) else 1) :=
          Finset.prod_congr rfl (fun i _ => by by_cases hi : i=u <;> simp [sets,hj,hi])
        _ = _ := by simp
  have he : iidColumns μ n E = μ {a} * μ (Iic a) ^ (n-1) * μ (Ici a) ^ (n-1) := by
    change (Measure.pi fun _ : Fin n => ν) (univ.pi N) = _
    rw [Measure.pi_pi]
    simp_rw [hcol]
    exact prod_exception u _ _
  rw [← he]
  exact measure_mono hs

theorem iid_value_law_noAtoms_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) :
    NoAtoms (Measure.map (boardValue hn) (iidColumns μ n)) ↔ NoAtoms μ := by
  constructor
  · intro h
    constructor
    intro a
    have hz := h.measure_singleton a
    rw [Measure.map_apply (measurable_boardValue hn) (measurableSet_singleton a)] at hz
    have bound := iid_value_atom_lower μ hn a
    change iidColumns μ n {b | boardValue hn b = a} = 0 at hz
    rw [hz] at bound
    by_contra ha
    have hl : μ (Iic a) ≠ 0 := fun h => ha (measure_mono_null (by simp) h)
    have hr : μ (Ici a) ≠ 0 := fun h => ha (measure_mono_null (by simp) h)
    exact (mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hl)) (pow_ne_zero _ hr)) (nonpos_iff_eq_zero.mp bound)
  · intro h
    exact iid_atomless_value_law μ hn

end GameUniqueness.AtomlessValue
