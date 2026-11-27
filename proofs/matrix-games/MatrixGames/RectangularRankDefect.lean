import MatrixGames.BinomialSingularityTransform
import MatrixGames.RectangularConvexHullBands
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Atom bounds for a fixed subspace and sequential exposure of a rectangular
matrix, valid without moment, centering, or symmetry assumptions. -/
open MeasureTheory Set Module
open scoped ENNReal NNReal BigOperators

namespace GameUniqueness.RectangularDefect

private theorem singleton_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ}
    (h : μ ≠ Measure.dirac x) : μ {x} < 1 := by
  apply lt_of_le_of_ne prob_le_one
  intro hx
  apply h
  have hc : μ ({x}ᶜ : Set ℝ) = 0 := by rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
    measure_univ,hx,tsub_self]
  ext s hs
  by_cases hm : x ∈ s
  · rw [Measure.dirac_apply_of_mem hm]
    exact le_antisymm prob_le_one (hx ▸ measure_mono (Set.singleton_subset_iff.mpr hm))
  · rw [Measure.dirac_apply' _ hs,indicator_of_not_mem hm]
    apply measure_mono_null _ hc
    intro z hz he
    have ez : z = x := he
    exact hm (ez ▸ hz)

/-- A uniform ceiling for every atom of any non-Dirac probability, without
symmetry or moment assumptions. -/
theorem nonDirac_atom_ceiling (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (nonDirac : ∀ x, μ ≠ Measure.dirac x) :
    ∃ a : ℝ≥0∞, a < 1 ∧ ∀ x : ℝ, μ {x} ≤ a := by
  by_cases hh : ∃ y : ℝ, 0 < μ {y}
  · obtain ⟨y,hy⟩ := hh
    let p := μ.real {y}
    have hp : 0 < p := ENNReal.toReal_pos hy.ne' (measure_ne_top _ _)
    have h1 : p < 1 := by
      simpa [p,measureReal_def] using (ENNReal.toReal_lt_toReal (measure_ne_top μ {y}) (by simp)).mpr
        (singleton_lt_one (nonDirac y))
    refine ⟨ENNReal.ofReal (max p (1-p)),?_,?_⟩
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (max_lt h1 (by linarith))
    · intro x
      rw [← ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      by_cases he : x = y
      · subst x; exact le_max_left _ _
      · have hd : Disjoint ({x}:Set ℝ) {y} := Set.disjoint_singleton.mpr he
        have h₂ : μ.real {x} + p ≤ 1 := (measureReal_union (μ := μ) hd
          (measurableSet_singleton _) (measure_ne_top _ _) (measure_ne_top _ _)).symm.le.trans measureReal_le_one
        exact (show μ.real {x} ≤ 1-p by linarith).trans (le_max_right _ _)
  · exact ⟨0,zero_lt_one,fun x => le_of_not_gt fun h => hh ⟨x,h⟩⟩

/-- The explicit ceiling max(P(X=0),1/2) works for every symmetric entry law. -/
theorem symmetric_atom_ceiling (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0) :
    max (μ {0}) (1/2) < 1 ∧ ∀ x : ℝ, μ {x} ≤ max (μ {0}) (1/2) := by
  refine ⟨max_lt (singleton_lt_one nonzero) (by norm_num),?_⟩
  intro x
  by_cases hx : x = 0
  · subst x; exact le_max_left _ _
  · apply le_trans _ (le_max_right _ _)
    have he := sym.measure_preimage (measurableSet_singleton x).nullMeasurableSet
    have he' : (fun u : ℝ => -u) ⁻¹' {x} = {-x} := by ext u; simp [neg_eq_iff_eq_neg]
    rw [he'] at he
    have dis : Disjoint ({x} : Set ℝ) {-x} := Set.disjoint_singleton.mpr (by intro h; apply hx; linarith)
    have h2 := (measureReal_union (μ := μ) dis (measurableSet_singleton _)
      (measure_ne_top _ _) (measure_ne_top _ _)).symm.le.trans measureReal_le_one
    simp only [measureReal_def,he] at h2
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by norm_num)).mp
    rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
    linarith

theorem ne_dirac_zero_of_second_pos (μ : Measure ℝ) (h : 0 < ∫ x : ℝ, x^2 ∂μ) :
    μ ≠ Measure.dirac 0 := by
  rintro rfl
  simp at h

private theorem separating_coordinates {I : Type*} [Fintype I] (W : Submodule ℝ (I → ℝ)) :
    ∃ S : Finset I, S.card ≤ finrank ℝ W ∧
      ∀ x y : W, (∀ i ∈ S, (x:I → ℝ) i = (y:I → ℝ) i) → x = y := by
  classical
  let f := fun i : I => (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ).comp W.subtype
  obtain ⟨J,u,hu,hspan,hind⟩ := exists_linearIndependent' ℝ f
  letI := Finite.of_injective u hu
  letI := Fintype.ofFinite J
  let S := Finset.univ.map (⟨u,hu⟩ : J ↪ I)
  refine ⟨S,by simpa [S,Subspace.dual_finrank_eq] using hind.fintype_card_le_finrank,?_⟩
  intro x y hh
  let eval := Module.Dual.eval ℝ W (x-y)
  have hker : Submodule.span ℝ (range (f ∘ u)) ≤ LinearMap.ker eval := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change (x:I → ℝ) (u j) - (y:I → ℝ) (u j) = 0
    exact sub_eq_zero.mpr (hh _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  rw [hspan] at hker
  apply Subtype.ext
  funext i
  exact sub_eq_zero.mp (hker (Submodule.subset_span (Set.mem_range_self i)))

/-- A random vector with independent identically distributed entries hits a
fixed subspace of codimension d with probability at most a^d, where a bounds
each single-entry atom. -/
theorem subspace_mass {I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ≥0∞) (ha : a ≤ 1) (atoms : ∀ x : ℝ, μ {x} ≤ a) (W : Submodule ℝ (I → ℝ)) :
    (Measure.pi fun _ : I => μ) (W : Set (I → ℝ)) ≤ a^(Fintype.card I - finrank ℝ W) := by
  classical
  obtain ⟨S,hcard,hcoord⟩ := separating_coordinates W
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) (fun i => i ∈ S)
  let X := (i : {i // i ∈ S}) → ℝ
  let Y := (i : {i // i ∉ S}) → ℝ
  let L : Measure X := Measure.pi fun _ : {i // i ∈ S} => μ
  let M : Measure Y := Measure.pi fun _ : {i // i ∉ S} => μ
  letI : IsProbabilityMeasure L := by dsimp [L]; infer_instance
  let D : Set (X × Y) := e.symm ⁻¹' (W : Set (I → ℝ))
  have hme : MeasurableSet D := e.symm.measurable W.closed_of_finiteDimensional.measurableSet
  have H : MeasurePreserving e (Measure.pi fun _ : I => μ) (L.prod M) := by
    dsimp only [e,L,M]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (fun i => i ∈ S) using 1
    congr 2
    apply Subsingleton.elim
  have hsame (x : X) : (Prod.mk x ⁻¹' D).Subsingleton := by
    intro y hy y' hy'
    let w : W := ⟨e.symm (x,y),hy⟩
    let w' : W := ⟨e.symm (x,y'),hy'⟩
    have hww := hcoord w w' (fun i hi => by
      have h := congrFun (congrArg Prod.fst (e.apply_symm_apply (x,y))) ⟨i,hi⟩
      have h' := congrFun (congrArg Prod.fst (e.apply_symm_apply (x,y'))) ⟨i,hi⟩
      exact h.trans h'.symm)
    exact congrArg Prod.snd (e.symm.injective (congrArg Subtype.val hww))
  have hbound (x : X) : M (Prod.mk x ⁻¹' D) ≤ a^(Fintype.card I - S.card) := by
    by_cases hn : (Prod.mk x ⁻¹' D).Nonempty
    · obtain ⟨y,hy⟩ := hn
      calc
        _ ≤ M {y} := measure_mono fun w hw => (hsame x hw hy : w = y)
        _ = ∏ i : {i // i ∉ S}, μ {y i} := by
          rw [← Set.univ_pi_singleton y]; exact Measure.pi_pi _ _
        _ ≤ ∏ _i : {i // i ∉ S}, a := Finset.prod_le_prod' fun i _ => atoms (y i)
        _ = _ := by simp
    · simp [Set.not_nonempty_iff_eq_empty.mp hn]
  have he : (Measure.pi fun _ : I => μ) (W : Set (I → ℝ)) = (L.prod M) D := by
    have hpre : e ⁻¹' D = (W : Set (I → ℝ)) := by ext z; simp [D]
    rw [← hpre]
    exact H.measure_preimage hme.nullMeasurableSet
  rw [he,Measure.prod_apply hme]
  apply (lintegral_mono hbound).trans
  simpa using pow_le_pow_right_of_le_one' ha (Nat.sub_le_sub_left hcard (Fintype.card I))

private def dependent (k d : ℕ) : Set (Fin k → Fin d → ℝ) := {x | ¬ LinearIndependent ℝ x}

private theorem dep_meas (k d : ℕ) : MeasurableSet (dependent k d) := by
  exact (isOpen_setOf_linearIndependent (𝕜 := ℝ) (E := Fin d → ℝ) (ι := Fin k)).measurableSet.compl

private theorem step (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ≥0∞)
    (ha : a ≤ 1) (atoms : ∀ x : ℝ, μ {x} ≤ a) (k d : ℕ) :
    RectangularBand.iid μ d (k+1) (dependent (k+1) d) ≤
      RectangularBand.iid μ d k (dependent k d) + a^(d-k) := by
  classical
  let ν := Measure.pi fun _ : Fin d => μ
  let ρ := RectangularBand.iid μ d k
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Fin d → ℝ) 0
  have H : MeasurePreserving e.symm (ν.prod ρ) (RectangularBand.iid μ d (k+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν) 0).symm
  let B := e.symm ⁻¹' dependent (k+1) d
  have hmB : MeasurableSet B := e.symm.measurable (dep_meas _ _)
  have hmass (u : Fin k → Fin d → ℝ) :
      ν ((fun r => (r,u)) ⁻¹' B) ≤ (dependent k d).indicator (fun _ => (1:ℝ≥0∞)) u + a^(d-k) := by
    by_cases h : LinearIndependent ℝ u
    · rw [indicator_of_not_mem (show u ∉ dependent k d from fun hh => hh h),zero_add]
      let W := Submodule.span ℝ (range u)
      have incl : (fun r => (r,u)) ⁻¹' B ⊆ (W : Set _) := by
        intro r hr
        by_contra hn
        have hli : LinearIndependent ℝ (Fin.cons r u) := linearIndependent_fin_cons.mpr ⟨h,hn⟩
        apply hr
        simpa [e,MeasurableEquiv.piFinSuccAbove] using hli
      have hc : finrank ℝ W = k := by simpa [W] using finrank_span_eq_card h
      exact (measure_mono incl).trans ((subspace_mass μ a ha atoms W).trans_eq (by rw [hc,Fintype.card_fin]))
    · rw [indicator_of_mem (show u ∈ dependent k d from h)]
      exact (prob_le_one : ν _ ≤ 1).trans (le_add_of_nonneg_right (zero_le _))
  rw [← H.measure_preimage (dep_meas _ _).nullMeasurableSet,Measure.prod_apply_symm hmB]
  apply (lintegral_mono hmass).trans
  rw [lintegral_add_left (measurable_const.indicator (dep_meas k d)),
    lintegral_indicator (dep_meas k d)]
  simp [ρ]

/-- Expose k independent rows in d coordinates. This sharper finite sum also
covers k = 0. -/
theorem dependent_le_geom (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ≥0∞) (ha : a ≤ 1)
    (atoms : ∀ x : ℝ, μ {x} ≤ a) (k d : ℕ) (hk : k ≤ d) :
    RectangularBand.iid μ d k {x | ¬ LinearIndependent ℝ x} ≤
      a^(d-k+1) * ∑ j ∈ Finset.range k, a^j := by
  change RectangularBand.iid μ d k (dependent k d) ≤ _
  induction k with
  | zero =>
    have h0 : dependent 0 d = ∅ := Set.Subset.antisymm (fun _ h => (h linearIndependent_empty_type).elim)
      (Set.empty_subset _)
    simp [h0]
  | succ k ih =>
    have h := (step μ a ha atoms k d).trans (add_le_add_right (ih (by omega)) _)
    apply h.trans_eq
    rw [Finset.sum_range_succ',show d-(k+1)+1 = d-k by omega,pow_zero,Finset.mul_sum,mul_add,mul_one]
    simp_rw [pow_succ a]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

private def flat (m n : ℕ) :
    (Fin m → Fin n → ℝ) ≃ᵐ (Fin m × Fin n → ℝ) where
  toFun x := fun p => x p.1 p.2
  invFun z := fun i j => z (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j)

private theorem flat_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    MeasurePreserving (flat m n) (RectangularBand.iid μ n m) (Measure.pi fun _ : Fin m × Fin n => μ) := by
  refine ⟨(flat m n).measurable,(Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply (flat m n).measurable (MeasurableSet.univ_pi hs)]
  have he : flat m n ⁻¹' univ.pi s =
      univ.pi (fun i : Fin m => univ.pi (fun j : Fin n => s (i,j))) := by
    ext z; simp [flat,mem_pi]
  rw [he]
  simp only [RectangularBand.iid,Measure.pi_pi,Fintype.prod_prod_type]

/-- Transposing a genuinely rectangular board sends its iid law to the iid law
in the reversed dimensions. -/
theorem transpose_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (i j : ℕ) :
    MeasurePreserving (fun b : RectangularBand.Board i j => fun u v => b v u)
      (RectangularBand.iid μ i j) (RectangularBand.iid μ j i) :=
  (MeasurePreserving.symm (flat i j) (flat_preserving μ i j)).comp
    ((TieRates.iid_restrict μ (Equiv.prodComm (Fin i) (Fin j)).toEmbedding).comp (flat_preserving μ j i))

private theorem geom_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ≥0∞) (ha : a < 1)
    (atoms : ∀ x : ℝ, μ {x} ≤ a) (k d : ℕ) (hk : k ≤ d) :
    RectangularBand.iid μ d k (dependent k d) ≤ a^(d-k+1)/(1-a) := by
  apply (dependent_le_geom μ a ha.le atoms k d hk).trans
  rw [div_eq_mul_inv,← ENNReal.tsum_geometric]
  exact mul_le_mul_left' (ENNReal.sum_le_tsum (Finset.range k)) _

private theorem rank_lt_rows_iff {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) :
    A.rank < k ↔ ¬ LinearIndependent ℝ A.row := by
  rw [A.rank_eq_finrank_span_row]
  have hle : finrank ℝ (Submodule.span ℝ (range A.row)) ≤ k := by
    simpa [Set.finrank] using (finrank_range_le_card (R := ℝ) A.row)
  rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin,Set.finrank]
  omega

theorem rank_defect_measurable (i j : ℕ) :
    MeasurableSet {b : RectangularBand.Board i j | Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j} := by
  rcases le_total j i with h|h
  · simpa only [min_eq_right h,rank_lt_rows_iff] using dep_meas j i
  · have ht : Measurable (fun b : RectangularBand.Board i j => fun (u : Fin i) (v : Fin j) => b v u) := by
      fun_prop
    have he : {b : RectangularBand.Board i j | Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j} =
        (fun b : RectangularBand.Board i j => fun u v => b v u) ⁻¹' dependent i j := by
      ext b
      change Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j ↔
        ¬ LinearIndependent ℝ (Matrix.row (Matrix.transpose b))
      rw [min_eq_left h,← rank_lt_rows_iff,Matrix.rank_transpose]
    rw [he]
    exact (dep_meas i j).preimage ht

/-- Finite rectangular rank-defect bound under the actual iid law, including
zero rows or zero columns. Its constant depends only on the atom bound. -/
theorem rectangular_rank_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ≥0∞) (ha : a < 1)
    (atoms : ∀ x : ℝ, μ {x} ≤ a) (i j : ℕ) :
    (RectangularBand.iid μ i j) {b | Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j} ≤
      a^(max i j-min i j+1)/(1-a) := by
  rcases le_total j i with h|h
  · rw [min_eq_right h,max_eq_left h]
    apply le_trans (measure_mono ?_) (geom_bound μ a ha atoms j i h)
    intro b hb hli
    have hfull := (show LinearIndependent ℝ (Matrix.row (b : Matrix (Fin j) (Fin i) ℝ)) from hli).rank_matrix
    exact (not_lt_of_ge (by simpa using hfull.ge)) hb
  · rw [min_eq_left h,max_eq_right h]
    let t := fun b : RectangularBand.Board i j => fun u v => b v u
    apply le_trans (b := (RectangularBand.iid μ i j) (t ⁻¹' dependent i j))
    · apply measure_mono
      intro b hb hli
      have hfull := (show LinearIndependent ℝ (Matrix.row (Matrix.transpose (b : Matrix (Fin j) (Fin i) ℝ))) from hli).rank_matrix
      rw [Matrix.rank_transpose,Fintype.card_fin] at hfull
      exact (not_lt_of_ge hfull.ge) hb
    · rw [(transpose_preserving μ i j).measure_preimage (dep_meas _ _).nullMeasurableSet]
      exact geom_bound μ a ha atoms i j h

theorem symmetric_rectangular_rank_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0)
    (i j : ℕ) :
    let a := max (μ {0}) (1/2)
    (RectangularBand.iid μ i j) {b | Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j} ≤
      a^(max i j-min i j+1)/(1-a) := by
  obtain ⟨ha,hat⟩ := symmetric_atom_ceiling μ sym nonzero
  exact rectangular_rank_bound μ _ ha hat i j

end GameUniqueness.RectangularDefect
