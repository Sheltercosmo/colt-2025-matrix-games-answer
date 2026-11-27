import MatrixGames.MarkedOptimalSupport
import MatrixGames.DeletionLikelihoodTails
import MatrixGames.MarkedSupportPoissonization
import MatrixGames.VertexCertificateProbability

/-! Transfer the actual marked support law between different row dimensions. -/
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
namespace GameUniqueness.ActualDeletion
open Selector ActualSupport DeletionTail

/-- Row-side labelled-support weight at ambient size n. -/
noncomputable def weight (n k : ℕ) (f : ℝ≥0) : ℝ :=
  (n.choose k : ℝ) * (f:ℝ)^(n-k)

theorem weight_nonneg (n k : ℕ) (f : ℝ≥0) : 0 ≤ weight n k f := by
  unfold weight; positivity

private theorem step (d k : ℕ) (f : ℝ≥0) :
    ((d+1-k:ℕ):ℝ) * weight (d+1) k f = (d+1:ℝ) * (f:ℝ) * weight d k f := by
  by_cases hk : k ≤ d
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa [weight,Poissonization.extensionWeight,show k+u+1-k = u+1 by omega,Nat.add_assoc]
      using Poissonization.one_deletion k u f
  · by_cases he : k = d+1
    · subst k
      simp [weight,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d)]
    · have hh : d+1 < k := by omega
      simp [weight,Nat.choose_eq_zero_of_lt hh,Nat.choose_eq_zero_of_lt (by omega : d < k)]

private theorem down_factor (n k j : ℕ) (hj : j < n) (f : ℝ≥0) :
    max 0 ((1-(k:ℝ)/n)-(j:ℝ)/n) / ((1-(j:ℝ)/n)*(f:ℝ)) =
      ((n-j-k:ℕ):ℝ) / (((n-j:ℕ):ℝ)*(f:ℝ)) := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hjn : j ≤ n := hj.le
  rw [Nat.cast_sub hjn]
  have hden : 1-(j:ℝ)/n = ((n:ℝ)-j)/n := by field_simp
  rw [hden]
  by_cases hk : k ≤ n-j
  · have h' : (k:ℝ)+j ≤ n := by exact_mod_cast (show k+j ≤ n by omega)
    have h : (k:ℝ) ≤ (n:ℝ)-j := by linarith
    rw [Nat.cast_sub hk,Nat.cast_sub hjn,max_eq_right (by
      rw [show 1-(k:ℝ)/n-j/n = ((n:ℝ)-j-k)/n by field_simp; ring]
      exact div_nonneg (by linarith) hpos.le)]
    field_simp
    ring
  · have h : n < j+k := by omega
    have hh : (n:ℝ) < j+k := by exact_mod_cast h
    rw [show n-j-k = 0 by omega,Nat.cast_zero,zero_div,max_eq_left (by
      rw [show 1-(k:ℝ)/n-j/n = ((n:ℝ)-j-k)/n by field_simp; ring]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le),zero_div]

private theorem up_factor (n k j : ℕ) (hn : 0 < n) (hk : k ≤ n) (f : ℝ≥0) :
    (f:ℝ)/(((1-(k:ℝ)/n)+((j:ℝ)+1)/n)/(1+((j:ℝ)+1)/n)) =
      (f:ℝ)*((n+j:ℕ)+1:ℝ)/((n+j+1-k:ℕ):ℝ) := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem weight_down (n k r : ℕ) (hr : r ≤ n) (f : ℝ≥0) :
    weight n k f * down n r (1-(k:ℝ)/n) f ≤ weight (n-r) k f := by
  induction r with
  | zero => simp [down]
  | succ r ih =>
    have hr' : r < n := by omega
    have hs : n-r = (n-(r+1))+1 := by omega
    change weight n k f * (∏ j ∈ Finset.range (r+1),
      max 0 (1-(k:ℝ)/n-(j:ℝ)/n)/((1-(j:ℝ)/n)*f)) ≤ _
    rw [Finset.prod_range_succ,← mul_assoc,down_factor n k r hr']
    have hd : 0 < (n-r : ℕ) := by omega
    have hpos : 0 < ((n-r:ℕ):ℝ) := by exact_mod_cast hd
    calc
      _ ≤ weight (n-r) k f * (((n-r-k:ℕ):ℝ)/(((n-r:ℕ):ℝ)*(f:ℝ))) :=
        mul_le_mul_of_nonneg_right (ih hr'.le) (by positivity)
      _ ≤ _ := by
        by_cases hf : f = 0
        · subst f
          simpa using weight_nonneg (n-(r+1)) k 0
        · have hfp : 0 < (f:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hf)
          rw [mul_div_assoc',div_le_iff₀ (mul_pos hpos hfp)]
          have z := step (n-(r+1)) k f
          rw [← hs] at z
          rw [mul_comm (weight (n-r) k f),z]
          rw [hs]
          push_cast
          exact le_of_eq (by ring)

theorem weight_up (n k r : ℕ) (hn : 0 < n) (hk : k ≤ n) (f : ℝ≥0) :
    weight n k f * up n r (1-(k:ℝ)/n) f = weight (n+r) k f := by
  induction r with
  | zero => simp [up]
  | succ r ih =>
    change weight n k f * (∏ j ∈ Finset.range (r+1),
      (f:ℝ)/(((1-(k:ℝ)/n)+((j:ℝ)+1)/n)/(1+((j:ℝ)+1)/n))) = _
    rw [Finset.prod_range_succ,← mul_assoc,up_factor n k r hn hk]
    change (weight n k f * up n r (1-(k:ℝ)/n) f) * _ = _
    rw [ih,mul_div_assoc']
    have hpos : (0:ℝ) < ((n+r+1-k:ℕ):ℝ) := by exact_mod_cast (show 0 < n+r+1-k by omega)
    rw [div_eq_iff hpos.ne']
    have h := step (n+r) k f
    rw [← Nat.add_assoc]
    linear_combination -h

private theorem lower_cdf_positive (μ : Measure ℝ) [NoAtoms μ] : ∀ᵐ x ∂μ, 0 < μ (Iic x) := by
  classical
  let Z := {x : ℝ | μ (Iic x) = 0}
  let M := {x : ℝ | x ∈ Z ∧ ∀ y ∈ Z, y ≤ x}
  have hM : M.Subsingleton := fun x hx y hy => le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  have hQ : ∀ q : ℚ, ∀ᵐ x ∂μ, (q:ℝ) ∈ Z → ¬ x ≤ (q : ℝ) := by
    intro q
    by_cases hq : (q:ℝ) ∈ Z
    · have hz : ∀ᵐ x ∂μ, x ∉ Iic (q:ℝ) := by
        rw [ae_iff]; simpa using hq
      exact hz.mono fun _ h _ => h
    · exact .of_forall fun _ h => (hq h).elim
  have htop : ∀ᵐ x ∂μ, x ∉ M := by rw [ae_iff]; simpa using hM.measure_zero μ
  filter_upwards [htop,ae_all_iff.mpr hQ] with x hmax hq
  apply pos_iff_ne_zero.mpr
  intro hn
  have hx : x ∈ Z := hn
  apply hmax
  refine ⟨hx,fun y hy => ?_⟩
  by_contra! hxy
  obtain ⟨q,hxq,hqy⟩ := exists_rat_btwn hxy
  exact hq q (measure_mono_null (Iic_subset_Iic.mpr hqy.le) hy) hxq.le

/-- Even for bounded or singular nonatomic entries, the actual fresh row has
strictly positive probability of passing almost surely. It suffices to fall
coordinatewise below a single old row. -/
theorem ae_F_pos {R C : Type*} [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    ∀ᵐ z ∂Measure.pi (fun _ : R × C => μ), 0 < F (Measure.pi fun _ : C => μ) (readBoard z) := by
  let i : R := Classical.choice inferInstance
  have h : ∀ j : C, ∀ᵐ z ∂Measure.pi (fun _ : R × C => μ), 0 < μ (Iic (z (i,j))) :=
    fun j => (Measure.tendsto_eval_ae_ae (μ := fun _ : R × C => μ) (i := (i,j))).eventually
      (lower_cdf_positive μ)
  filter_upwards [ae_all_iff.mpr h] with z hz
  let A := readBoard z
  let η := Measure.pi fun _ : C => μ
  have hpos : 0 < η (univ.pi fun j => Iic (z (i,j))) := by
    rw [show η = Measure.pi (fun _ : C => μ) by rfl,Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => (hz j).ne')
  have hh : (univ.pi fun j => Iic (z (i,j))) ⊆ {r | ∑ j, r j*q A j ≤ v A} := by
    intro r hr
    exact (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hr j (by simp))
      ((optimal A).2.1.1 j))).trans ((optimal A).2.2 i)
  have hp : 0 < (F η A : ℝ≥0∞) := by rw [coe_F]; exact hpos.trans_le (measure_mono hh)
  exact_mod_cast hp

abbrev Flat (n m : ℕ) := Fin n × Fin m → ℝ
noncomputable abbrev law (μ : Measure ℝ) (n m : ℕ) : Measure (Flat n m) := Measure.pi fun _ => μ

noncomputable def passF {I J : Type*} [Fintype I] [Fintype J] (μ : Measure ℝ)
    (z : I × J → ℝ) : ℝ≥0 := (mark μ (readBoard z)).1

private theorem read_meas {I J : Type*} : Measurable (readBoard (R := I) (C := J)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j)

theorem measurable_passF {I J : Type*} [Fintype I] [Fintype J] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : Measurable (passF (I := I) (J := J) μ) :=
  (mark_measurable μ).fst.comp read_meas

private def slice {I J : Type*} [Fintype I] [Fintype J] (k : ℕ) : Set (I × J → ℝ) :=
  {z | K (readBoard z) = k ∧ colK (readBoard z) = k}

private theorem slice_meas {I J : Type*} [Fintype I] [Fintype J] (k : ℕ) :
    MeasurableSet (slice (I := I) (J := J) k) := ((measurable_K (measurableSet_singleton k)).inter
      (measurable_colK (measurableSet_singleton k))).preimage read_meas

private theorem support_card_comp {I J : Type*} [Fintype I] [Fintype J] (x : I → ℝ) (e : J ≃ I) :
    (support (x ∘ e)).card = (support x).card := by
  classical
  let ee : support (x ∘ e) ≃ support x := e.subtypeEquiv (fun j => by simp [support])
  simpa using Fintype.card_congr ee

private theorem canonical_slice (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n m k : ℕ) (hk : 0 < k) (hn : k ≤ n) (hm : k ≤ m) (D : Set ℝ≥0) (hd : MeasurableSet D) :
    (law μ n m) (passF μ ⁻¹' D ∩ slice k) =
      n.choose k * m.choose k * ∫⁻ A in markedCore μ (Prod.fst ⁻¹' D),
        (F (Measure.pi fun _ : Fin k => μ) A : ℝ≥0∞)^(n-k) *
        (G (Measure.pi fun _ : Fin k => μ) A : ℝ≥0∞)^(m-k) ∂iid μ (Fin k) (Fin k) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  letI : Nonempty (Fin n) := ⟨⟨0,hk.trans_le hn⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0,hk.trans_le hm⟩⟩
  let I := Fin k ⊕ Fin (n-k)
  let J := Fin k ⊕ Fin (m-k)
  have ci : Fintype.card I = n := by simp [I, Nat.add_sub_of_le hn]
  have cj : Fintype.card J = m := by simp [J, Nat.add_sub_of_le hm]
  let σ : I ≃ Fin n := Fintype.equivFinOfCardEq ci
  let τ : J ≃ Fin m := Fintype.equivFinOfCardEq cj
  let E : Set (I × J → ℝ) := passF μ ⁻¹' D ∩ slice k
  have hE : MeasurableSet E := ((measurable_passF μ) hd).inter (slice_meas _)
  have H := iid_marked_support_formula (R := Fin k) (C := Fin k) (U := Fin (n-k)) (V := Fin (m-k))
    μ (Prod.fst ⁻¹' D) (measurable_fst hd) rfl
  simp only [Fintype.card_fin] at H
  have H' : (Measure.pi fun _ : I × J => μ) E = _ := H
  calc
    _ = (Measure.pi fun _ : I × J => μ) E := by
      rw [← (TieRates.iid_restrict μ (σ.prodCongr τ).toEmbedding).measure_preimage hE.nullMeasurableSet]
      apply measure_congr
      filter_upwards [ae_mark_invariance μ σ τ] with z h
      let A := readBoard z
      let B := pulled A σ τ
      change mark μ B = mark μ A ∧ p B = (p A) ∘ σ ∧ q B = (q A) ∘ τ at h
      change ((_ : ℝ≥0) ∈ D ∧ K A = k ∧ colK A = k) = ((mark μ B).1 ∈ D ∧ K B = k ∧ colK B = k)
      simp only [K,colK,h.1,h.2.1,h.2.2,support_card_comp]
      rfl
    _ = _ := by simpa [I,J,ci,cj,Nat.add_sub_of_le hn,Nat.add_sub_of_le hm] using H'

private theorem slice_empty {n m k : ℕ} (h : n < k ∨ m < k) : (slice k : Set (Flat n m)) = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false,iff_false]
  rintro ⟨hr,hc⟩
  have hr' := Finset.card_le_univ (support (p (readBoard z)))
  have hc' := Finset.card_le_univ (support (q (readBoard z)))
  simp only [Fintype.card_fin] at hr' hc'
  change (support _).card = k at hr hc
  omega

private noncomputable def coreF (μ : Measure ℝ) {k : ℕ} (A : Board (Fin k) (Fin k)) : ℝ≥0 :=
  F (Measure.pi fun _ : Fin k => μ) A
private noncomputable def coreG (μ : Measure ℝ) {k : ℕ} (A : Board (Fin k) (Fin k)) : ℝ≥0 :=
  G (Measure.pi fun _ : Fin k => μ) A
private noncomputable def coreLaw (μ : Measure ℝ) (k : ℕ) :=
  (iid μ (Fin k) (Fin k)).restrict (markedCore μ Set.univ)
private noncomputable def W (n k : ℕ) (f : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (weight n k f)

private theorem W_eq (n k : ℕ) (f : ℝ≥0) :
    W n k f = (n.choose k : ℝ≥0∞)*(f : ℝ≥0∞)^(n-k) := by
  simp [W,weight,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_pow (by positivity : 0 ≤ (f:ℝ))]

private theorem weighted_slice (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n m k : ℕ) (hk : 0 < k) (g : ℝ≥0 → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z in slice k, g (passF μ z) ∂law μ n m =
      ∫⁻ A, W n k (coreF μ A) * W m k (coreG μ A) * g (coreF μ A) ∂coreLaw μ k := by
  classical
  by_cases h : n < k ∨ m < k
  · rw [slice_empty h]
    rcases h with h|h <;> simp [W_eq,Nat.choose_eq_zero_of_lt h]
  push_neg at h
  let ϕ := fun A : Board (Fin k) (Fin k) => W n k (coreF μ A) * W m k (coreG μ A)
  have hF : Measurable (coreF (k := k) μ) := measurable_F _
  have hG : Measurable (coreG (k := k) μ) := measurable_G _
  have hϕ : Measurable ϕ := by
    dsimp [ϕ]; simp only [W_eq]
    exact (measurable_const.mul (hF.coe_nnreal_ennreal.pow_const _)).mul
      (measurable_const.mul (hG.coe_nnreal_ennreal.pow_const _))
  have he : ((law μ n m).restrict (slice k)).map (passF μ) =
      ((coreLaw μ k).withDensity ϕ).map (coreF μ) := by
    ext D hD
    rw [Measure.map_apply (measurable_passF μ) hD,Measure.restrict_apply ((measurable_passF μ) hD),
      Measure.map_apply hF hD,withDensity_apply _ (hF hD),canonical_slice μ n m k hk h.1 h.2 D hD]
    have hs : coreF μ ⁻¹' D ∩ markedCore (R := Fin k) (C := Fin k) μ univ =
        markedCore μ (Prod.fst ⁻¹' D) := by
      ext A
      simp only [markedCore,mem_inter_iff,mem_preimage,mem_setOf_eq,mem_univ,and_true]
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ coreF μ A ∈ D)
      tauto
    unfold coreLaw
    rw [Measure.restrict_restrict (hF hD),hs]
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_congr
    intro A
    simp only [ϕ,W_eq,coreF,coreG]
    ac_rfl
  rw [← lintegral_map hg (measurable_passF μ),he,lintegral_map hg hF]
  exact lintegral_withDensity_eq_lintegral_mul _ hϕ (hg.comp hF)

private theorem slice_disjoint {n m : ℕ} : Pairwise (fun i j : ℕ =>
    Disjoint (slice (i+1) : Set (Flat n m)) (slice (j+1))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  exact hij (Nat.add_right_cancel (hi.1.symm.trans hj.1))

private theorem slice_cover (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) :
    (univ : Set (Flat n m)) =ᵐ[law μ n m] ⋃ i : ℕ, slice (i+1) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  filter_upwards [iid_atomless_unique_equal_support (R := Fin n) (C := Fin m) μ] with z hz
  obtain ⟨w,hu,x,y,hx,hy,he⟩ := hz
  let A := readBoard z
  obtain ⟨_,hr,hc⟩ := eq_of_unique (A := A) hu hx hy
  have hxy : K A = colK A := by change (support _).card = (support _).card; rw [hr,hc,he]
  have hsum : 0 < ∑ i, p A i := by rw [(optimal A).1.1.2]; norm_num
  have hex : ∃ i, 0 < p A i := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos (fun i _ => h i))) hsum
  obtain ⟨i,hi⟩ := hex
  have hk : 0 < K A := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  change (z ∈ (univ : Set (Flat n m))) = (z ∈ ⋃ i : ℕ, slice (i+1))
  apply propext
  simp only [mem_univ,true_iff,mem_iUnion]
  exact ⟨K A-1,show K A = K A-1+1 ∧ colK A = K A-1+1 by omega⟩

/-- Sum of the nonnegative likelihood over the original game. The comparison
dimension may be zero; positive-support cells there have mass zero. -/
private theorem transfer_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n m d : ℕ) (hn : 0 < n) (hm : 0 < m) (L : ℕ → ℝ≥0 → ℝ)
    (hL : ∀ k, Measurable (L k)) (hW : ∀ k ≤ n, ∀ f, weight n k f * L k f ≤ weight d k f) :
    ∫⁻ z, ENNReal.ofReal (L (K (readBoard z)) (passF μ z)) ∂law μ n m ≤ 1 := by
  let g := fun z : Flat n m => ENNReal.ofReal (L (K (readBoard z)) (passF μ z))
  change ∫⁻ z, g z ∂law μ n m ≤ 1
  calc
    _ = ∫⁻ z in (univ : Set (Flat n m)), g z ∂law μ n m := by rw [Measure.restrict_univ]
    _ = ∑' i : ℕ, ∫⁻ z in slice (i+1), g z ∂law μ n m := by
      rw [setLIntegral_congr (slice_cover μ hn hm),lintegral_iUnion (fun i => slice_meas (i+1)) slice_disjoint]
    _ ≤ ∑' i : ℕ, (law μ d m) (slice (i+1)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      let k := i+1
      have hk : 0 < k := Nat.succ_pos i
      by_cases hkn : k ≤ n
      · have hcell : ∫⁻ z in slice k, g z ∂law μ n m =
            ∫⁻ z in slice k, ENNReal.ofReal (L k (passF μ z)) ∂law μ n m :=
          setLIntegral_congr_fun (slice_meas k) (.of_forall fun z hz => by
            change ENNReal.ofReal (L (K (readBoard z)) _) = _; rw [hz.1])
        change (∫⁻ z in slice k, g z ∂law μ n m) ≤ (law μ d m) (slice k)
        rw [hcell,weighted_slice μ n m k hk (fun f => ENNReal.ofReal (L k f)) (hL k).ennreal_ofReal]
        have hmass := weighted_slice μ d m k hk (fun _ => 1) measurable_const
        simp only [lintegral_const,Measure.restrict_apply_univ,one_mul,mul_one] at hmass
        rw [hmass]
        apply lintegral_mono
        intro A
        let f := coreF μ A
        have hx : W n k f * ENNReal.ofReal (L k f) ≤ W d k f := by
          unfold W
          rw [← ENNReal.ofReal_mul (weight_nonneg _ _ _)]
          exact ENNReal.ofReal_le_ofReal (hW k hkn f)
        exact (mul_right_comm _ _ _).le.trans (mul_le_mul_right' hx _)
      · have he := slice_empty (m := m) (Or.inl (lt_of_not_ge hkn))
        simp only [show i+1 = k by rfl,he,setLIntegral_empty,zero_le]
    _ ≤ 1 := by
      rw [← measure_iUnion slice_disjoint (fun i => slice_meas (i+1))]
      exact prob_le_one

noncomputable def Q {n m : ℕ} (z : Flat n m) : ℝ := 1-(K (readBoard z):ℝ)/n

private theorem Q_mem {n m : ℕ} (hn : 0 < n) (z : Flat n m) : 0 ≤ Q z ∧ Q z ≤ 1 := by
  have hk : K (readBoard z) ≤ n := by simpa [K] using Finset.card_le_univ (support (p (readBoard z)))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (K (readBoard z):ℝ) ≤ n := by exact_mod_cast hk
  exact ⟨sub_nonneg.mpr ((div_le_one hn').mpr hk'),sub_le_self _ (by positivity)⟩

private theorem measurable_Q (n m : ℕ) : Measurable (@Q n m) :=
  measurable_const.sub (((Measurable.of_discrete : Measurable (fun k : ℕ => (k:ℝ))).comp
    (measurable_K.comp read_meas)).div_const _)

private theorem expectation_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hb : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ 1) : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 1 := by
  have hx : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall hp
  have hi : Integrable f μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hx).mpr (hb.trans_lt (by simp))⟩
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hx,ENNReal.ofReal_one]
  exact hb

/-- Both likelihood expectations on the original iid rectangular board. For deletion
of all rows the bound still holds; a positive-dimensional support cannot fit in zero rows. -/
theorem iid_likelihoods (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (r : ℕ) (hr : r ≤ n) :
    (Integrable (fun z => down n r (Q z) (passF μ z)) (law μ n m) ∧
      (∫ z, down n r (Q z) (passF μ z) ∂law μ n m) ≤ 1) ∧
    (Integrable (fun z => up n r (Q z) (passF μ z)) (law μ n m) ∧
      (∫ z, up n r (Q z) (passF μ z) ∂law μ n m) ≤ 1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf := (measurable_passF (I := Fin n) (J := Fin m) μ).coe_nnreal_real
  have hq := measurable_Q n m
  constructor
  · apply expectation_bound
    · unfold down
      fun_prop
    · intro z
      apply Finset.prod_nonneg
      intro j hj
      have hjn : (j:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le.trans hr
      exact div_nonneg (le_max_left _ _) (mul_nonneg (sub_nonneg.mpr
        ((div_le_one hn').mpr hjn)) (passF μ z).property)
    · exact transfer_bound μ n m (n-r) hn hm (fun k f => down n r (1-(k:ℝ)/n) f)
        (by intro k; unfold down; fun_prop) (fun k _ f => weight_down n k r hr f)
  · apply expectation_bound
    · unfold up
      fun_prop
    · intro z
      apply Finset.prod_nonneg
      intro j _
      have := (Q_mem hn z).1
      exact div_nonneg (passF μ z).property (by positivity)
    · exact transfer_bound μ n m (n+r) hn hm (fun k f => up n r (1-(k:ℝ)/n) f)
        (by intro k; unfold up; fun_prop) (fun k hk f => (weight_up n k r hn hk f).le)

/-- Dimension-uniform, two-sided concentration for the actual fresh-row passing
probability and the observed fraction of unused rows. No moment or symmetry assumption. -/
theorem iid_F_concentration (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (h : ℝ) (hh : 0 < h) (h1 : h ≤ 1) :
    (law μ n m).real {z : Flat n m | h ≤ |Q z - (passF μ z : ℝ)|} ≤
      2 * Real.exp (1/4-(n:ℝ)*h^2/16) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let f := fun z : Flat n m => if 0 < passF μ z then (passF μ z : ℝ) else 1
  have he : f =ᵐ[law μ n m] fun z => (passF μ z : ℝ) := (ae_F_pos (R := Fin n) (C := Fin m) μ).mono
    fun _ h => if_pos h
  have hpos (z : Flat n m) : 0 < f z ∧ f z ≤ 1 := by
    dsimp only [f]; split_ifs with hh
    · exact ⟨by exact_mod_cast hh,by exact_mod_cast F_le_one _ (readBoard z)⟩
    · norm_num
  have hE : {z : Flat n m | h ≤ |Q z - (passF μ z : ℝ)|} =ᵐ[law μ n m] {z | h ≤ |Q z-f z|} :=
    he.mono fun z hz => by change (h ≤ |Q z-(passF μ z:ℝ)|) = (h ≤ |Q z-f z|); rw [hz]
  rw [measureReal_congr hE]
  apply concentration_of_likelihoods (law μ n m) Q f n hn (Q_mem hn) hpos h hh h1
  · intro r hr
    obtain ⟨hi,hb⟩ := (iid_likelihoods μ n m hn hm r hr).1
    have hval : (fun z => down n r (Q z) (f z)) =ᵐ[law μ n m] fun z => down n r (Q z) (passF μ z) :=
      he.mono fun z hz => congrArg (down n r (Q z)) hz
    exact ⟨hi.congr hval.symm,(integral_congr_ae hval).le.trans hb⟩
  · intro r hr
    obtain ⟨hi,hb⟩ := (iid_likelihoods μ n m hn hm r hr).2
    have hval : (fun z => up n r (Q z) (f z)) =ᵐ[law μ n m] fun z => up n r (Q z) (passF μ z) :=
      he.mono fun z hz => congrArg (up n r (Q z)) hz
    exact ⟨hi.congr hval.symm,(integral_congr_ae hval).le.trans hb⟩

end GameUniqueness.ActualDeletion
