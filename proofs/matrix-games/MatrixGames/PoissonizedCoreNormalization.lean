import MatrixGames.PoissonizedSupportStrata
import MatrixGames.SupportDeletionLikelihood

/-! Full normalization of the actual marked Poissonized core measure. -/
namespace GameUniqueness.PoissonBridge
open Set MeasureTheory ProbabilityTheory ActualSupport Poissonization Selector ActualDeletion
open scoped ENNReal NNReal BigOperators

private def slice {I J : Type*} [Fintype I] [Fintype J] (k : ℕ) : Set (I × J → ℝ) :=
  {b | K (readBoard b) = k ∧ colK (readBoard b) = k}

private theorem measurable_slice {I J : Type*} [Fintype I] [Fintype J] (k : ℕ) :
    MeasurableSet (slice (I := I) (J := J) k) := by
  have hm : Measurable (readBoard (R := I) (C := J)) := by unfold readBoard; fun_prop
  exact ((measurable_K (measurableSet_singleton k)).inter
    (measurable_colK (measurableSet_singleton k))).preimage hm

private theorem support_comp {I J : Type*} [Fintype I] [Fintype J] (x : I → ℝ) (e : J ≃ I) :
    (support (x ∘ e)).card = (support x).card := by
  classical
  let ee : support (x ∘ e) ≃ support x := e.subtypeEquiv (fun j => by simp [support])
  simpa using Fintype.card_congr ee

theorem canonical_cell_marked (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (k u v : ℕ) (hk : 0<k) (D : Set Mark) (hD : MeasurableSet D) :
    cellProbability μ k u v D = law μ (k+u) (k+v)
      {z | mark μ (readBoard z) ∈ D ∧ K (readBoard z)=k ∧ colK (readBoard z)=k} := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  letI : Nonempty (Fin (k+u)) := ⟨⟨0,by omega⟩⟩
  letI : Nonempty (Fin (k+v)) := ⟨⟨0,by omega⟩⟩
  let σ := finSumFinEquiv (m := k) (n := u)
  let τ := finSumFinEquiv (m := k) (n := v)
  have mp := TieRates.iid_restrict μ (σ.prodCongr τ).toEmbedding
  have hm : Measurable (readBoard (R := Fin k ⊕ Fin u) (C := Fin k ⊕ Fin v)) := by unfold readBoard; fun_prop
  have hs : MeasurableSet {z : (Fin k ⊕ Fin u) × (Fin k ⊕ Fin v) → ℝ |
      mark μ (readBoard z) ∈ D ∧ K (readBoard z)=k ∧ colK (readBoard z)=k} :=
    (((mark_measurable μ).comp hm) hD).inter (measurable_slice k)
  unfold cellProbability
  rw [←mp.measure_preimage hs.nullMeasurableSet]
  apply measure_congr
  filter_upwards [ae_mark_invariance μ σ τ] with z h
  let A := readBoard z
  let B := pulled A σ τ
  change mark μ B=mark μ A ∧ p B=p A ∘ σ ∧ q B=q A ∘ τ at h
  change (mark μ B ∈ D ∧ K B=k ∧ colK B=k) = (mark μ A ∈ D ∧ K A=k ∧ colK A=k)
  simp [K,colK,h.1,h.2.1,h.2.2,support_comp]

private theorem canonical_cell (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (k u v : ℕ) (hk : 0<k) : cellProbability μ k u v univ = law μ (k+u) (k+v) (slice k) := by
  simpa [slice] using canonical_cell_marked μ k u v hk univ MeasurableSet.univ

private theorem invalid_slice (μ : Measure ℝ) (n m k : ℕ) (h : n<k ∨ m<k) :
    law μ n m (slice k) = 0 := by
  have e : (slice k : Set (Flat n m)) = ∅ := by
    ext z
    simp only [mem_empty_iff_false,iff_false]
    intro hz
    obtain ⟨hr,hc⟩ := hz
    have h₁ := Finset.card_le_univ (support (p (readBoard z)))
    have h₂ := Finset.card_le_univ (support (q (readBoard z)))
    simp only [Fintype.card_fin] at h₁ h₂
    change (support _).card=k at hr hc
    omega
  rw [e,measure_empty]

private theorem slice_partition (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n m : ℕ) (hn : 0<n) (hm : 0<m) : ∑' k : ℕ, law μ n m (slice (k+1)) = 1 := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hd : Pairwise (fun k j : ℕ => Disjoint (slice (k+1) : Set (Flat n m)) (slice (j+1))) :=
    fun _ _ h => disjoint_left.mpr fun _ ha hb => h (Nat.add_right_cancel (ha.1.symm.trans hb.1))
  rw [←measure_iUnion hd (fun k => measurable_slice (k+1)),←measure_univ (μ := law μ n m)]
  apply measure_congr
  filter_upwards [iid_atomless_unique_equal_support (R := Fin n) (C := Fin m) μ] with z hz
  obtain ⟨v,hv,p₀,q₀,hp,hq,hcard⟩ := hz
  let A := readBoard z
  obtain ⟨_,hr,hc⟩ := eq_of_unique (A := A) hv hp hq
  have eq : K A=colK A := by change (support _).card=(support _).card; rw [hr,hc,hcard]
  have positive : ∃ j, 0 < p A j := by
    by_contra! h
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    linarith [(optimal A).1.1.2]
  obtain ⟨j,hj⟩ := positive
  have hk : 0<K A := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  apply propext
  change (z ∈ ⋃ i : ℕ, (slice (i+1) : Set (Flat n m))) ↔ z ∈ (univ : Set (Flat n m))
  simp only [mem_iUnion,mem_univ,iff_true]
  exact ⟨K A-1,show K A=K A-1+1 ∧ colK A=K A-1+1 by omega⟩

private theorem shift_sum {f : ℕ → ℝ≥0∞} (k : ℕ) (h : ∀ j<k, f j=0) :
    ∑' u, f (k+u) = ∑' n, f n := by
  have H := Summable.sum_add_tsum_nat_add' (f := f) (k := k) ENNReal.summable
  have e : ∑ j ∈ Finset.range k, f j=0 := Finset.sum_eq_zero fun j hj => h _ (Finset.mem_range.mp hj)
  rw [e,zero_add] at H
  simpa only [Nat.add_comm k] using H

/-- The mixture on positive rectangular dimensions has exactly the
original independent probability of both Poisson dimensions being positive. -/
theorem total_mixed_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (r s : ℝ≥0) :
    ∑' k : ℕ, ∫⁻ A in markedCore μ univ, markMass r s (mark μ A).1 (mark μ A).2.1 (k+1)
      ∂iid μ (Fin (k+1)) (Fin (k+1)) =
      (∑' n : ℕ, poissonPMF r (n+1)) * (∑' m : ℕ, poissonPMF s (m+1)) := by
  let J := fun (k n m : ℕ) => poissonPMF r n * poissonPMF s m * law μ n m (slice (k+1))
  have row k n : ∑' v : ℕ, J k n (k+1+v) = ∑' m, J k n m :=
    shift_sum _ fun m hm => by dsimp [J]; rw [invalid_slice μ _ _ _ (Or.inr hm),mul_zero]
  have col k : ∑' u : ℕ, ∑' m, J k (k+1+u) m = ∑' n, ∑' m, J k n m :=
    shift_sum (f := fun n => ∑' m, J k n m) _ fun n hn => by simp [J,invalid_slice μ _ _ _ (Or.inl hn)]
  have collapse k : (∫⁻ A in markedCore μ univ, markMass r s (mark μ A).1 (mark μ A).2.1 (k+1)
      ∂iid μ (Fin (k+1)) (Fin (k+1))) = ∑' n, ∑' m, J k n m := by
    rw [←game_marginal μ _ (Nat.succ_pos k) univ MeasurableSet.univ]
    simp_rw [canonical_cell μ _ _ _ (Nat.succ_pos k)]
    change ∑' u, ∑' v, J k (k+1+u) (k+1+v) = _
    simp_rw [row]
    exact col k
  simp_rw [collapse]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_comm (f := fun k m => J k _ m)]
  have sJ n m : (∑' k, J k n m) = if 0<n ∧ 0<m then poissonPMF r n * poissonPMF s m else 0 := by
    dsimp only [J]
    rw [ENNReal.tsum_mul_left]
    split_ifs with h
    · rw [slice_partition μ _ _ h.1 h.2,mul_one]
    · push_neg at h
      by_cases hn : n=0
      · simp only [mul_eq_zero,ENNReal.tsum_eq_zero]
        exact Or.inr fun k => invalid_slice μ _ _ _ (Or.inl (by omega))
      · have hm : m=0 := Nat.eq_zero_of_le_zero (h (Nat.pos_of_ne_zero hn))
        simp only [mul_eq_zero,ENNReal.tsum_eq_zero]
        exact Or.inr fun k => invalid_slice μ _ _ _ (Or.inr (by omega))
  simp_rw [sJ]
  have shift (f : ℕ→ℝ≥0∞) : (∑' n, if 0<n then f n else 0) = ∑' n, f (n+1) := by
    have h0 (j : ℕ) (hj : j<1) : (if 0<j then f j else 0)=0 := if_neg (by omega)
    rw [←shift_sum (f := fun n => if 0<n then f n else 0) 1 h0]
    simp [add_comm]
  calc
    _ = ∑' n, if 0<n then poissonPMF r n*(∑' m, if 0<m then poissonPMF s m else 0) else 0 := by
      congr 1; ext n
      by_cases h : 0<n
      · simp [h,←ENNReal.tsum_mul_left,mul_ite]
      · simp [h]
    _ = _ := by rw [shift]; simp_rw [shift]; rw [ENNReal.tsum_mul_right]

end GameUniqueness.PoissonBridge
