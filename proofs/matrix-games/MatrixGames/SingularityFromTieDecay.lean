import MatrixGames.MixedSingularityAndTieDecay
import MatrixGames.FairSignEndpoints
import MatrixGames.BinomialMaskWindow

/-! Quantitative converse from the tie event back to square singularity. -/
namespace GameUniqueness.ReverseTieRank
open MeasureTheory Set Module Real RankGame
open scoped Classical ENNReal BigOperators

noncomputable def rnk {m d : ℕ} (A : Fin m → Fin d → ℝ) : ℕ := Matrix.rank (A : Matrix (Fin m) (Fin d) ℝ)

private theorem rank_cons {m d : ℕ} (A : Fin m → Fin d → ℝ) (r : Fin d → ℝ) :
    rnk (Fin.cons r A) = if r∈Submodule.span ℝ (range A) then rnk A else rnk A+1 := by
  change Matrix.rank (Fin.cons r A : Matrix _ _ ℝ) = _
  simp only [rnk,Matrix.rank_eq_finrank_span_row,Matrix.row,Fin.range_cons]
  split_ifs with h
  · change finrank ℝ (Submodule.span ℝ (range (Fin.cons r A : Fin (m+1) → Fin d → ℝ))) = _
    rw [Fin.range_cons r A,Submodule.span_insert_eq_span h]
  · let W := Submodule.span ℝ (range A)
    have hz : r≠0 := by intro z; exact h (z ▸ W.zero_mem)
    have hd : Disjoint W (Submodule.span ℝ {r}) := Submodule.disjoint_span_singleton_of_not_mem h
    change finrank ℝ (Submodule.span ℝ (range (Fin.cons r A : Fin (m+1) → Fin d → ℝ))) = _
    rw [Fin.range_cons r A,Submodule.span_insert,sup_comm]
    have hh := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {r})
    rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hz] at hh
    exact hh

theorem measurable_rank (m d : ℕ) : Measurable (@rnk m d) := by
  induction m with
  | zero =>
    have hh : @rnk 0 d = fun _ => 0 := by funext A; simp [rnk,Matrix.rank_eq_finrank_span_row]
    rw [hh]; exact measurable_const
  | succ m ih =>
    let tail := fun A : Fin (m+1) → Fin d → ℝ => fun i : Fin m => A i.succ
    have hm : Measurable tail := measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have he := (AtomicBridge.span_event_meas (I := Fin m) (J := Fin d)).preimage (hm.prodMk (measurable_pi_apply 0))
    have eqn (A : Fin (m+1) → Fin d → ℝ) : rnk A =
        (if A 0 ∈ Submodule.span ℝ (range (tail A)) then rnk (tail A) else rnk (tail A)+1) := by
      convert rank_cons (tail A) (A 0) using 2
      exact (Fin.cons_self_tail A).symm
    rw [show @rnk (m+1) d = _ from funext eqn]
    exact Measurable.ite he (ih.comp hm) ((ih.comp hm).add_const 1)

noncomputable def rankMass (μ : Measure ℝ) (m d : ℕ) (S : Set ℕ) : ℝ≥0∞ :=
  RectangularBand.iid μ d m ((@rnk m d) ⁻¹' S)

private theorem grow (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ≥0∞) (ha : a≤1)
    (atoms : ∀ x : ℝ, μ {x}≤a) (m d : ℕ) (S T : Set ℕ)
    (prop : ∀ r∈S, r<d ∧ r+1∈T) :
    (1-a)*rankMass μ m d S ≤ rankMass μ (m+1) d T := by
  let ν := Measure.pi fun _ : Fin d => μ
  let ρ := RectangularBand.iid μ d m
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Fin d → ℝ) 0
  have H : MeasurePreserving e.symm (ν.prod ρ) (RectangularBand.iid μ d (m+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => ν) 0).symm
  let E := (@rnk m d) ⁻¹' S
  let F := (@rnk (m+1) d) ⁻¹' T
  have hmE : MeasurableSet E := measurable_rank _ _ (Set.to_countable _).measurableSet
  have hmF : MeasurableSet F := measurable_rank _ _ (Set.to_countable _).measurableSet
  let B := e.symm ⁻¹' F
  have hmB : MeasurableSet B := e.symm.measurable hmF
  have pt (u : Fin m → Fin d → ℝ) : E.indicator (fun _ => 1-a) u ≤ ν ((fun r => (r,u)) ⁻¹' B) := by
    by_cases hu : u ∈ E
    · rw [indicator_of_mem hu]
      let W := Submodule.span ℝ (range u)
      have inc : (W : Set _)ᶜ ⊆ (fun r => (r,u)) ⁻¹' B := by
        intro r hr
        change rnk (e.symm (r,u)) ∈ T
        have eqn : e.symm (r,u)=Fin.cons r u := by simp [e,MeasurableEquiv.piFinSuccAbove]; rfl
        change r∉Submodule.span ℝ (range u) at hr
        rw [eqn,rank_cons,if_neg hr]
        exact (prop _ hu).2
      apply (le_trans _ (measure_mono inc))
      rw [measure_compl W.closed_of_finiteDimensional.measurableSet (measure_ne_top _ _),measure_univ]
      apply tsub_le_tsub_left
      have bd := RectangularDefect.subspace_mass μ a ha atoms W
      have dim : finrank ℝ W=rnk u := (Matrix.rank_eq_finrank_span_row _).symm
      rw [Fintype.card_fin,dim] at bd
      exact bd.trans (by simpa using pow_le_pow_right_of_le_one' ha (show 1≤d-rnk u by have hd := (prop _ hu).1; omega))
    · rw [indicator_of_not_mem hu]; exact zero_le _
  change (1-a)*ρ E ≤ (RectangularBand.iid μ d (m+1)) F
  rw [←H.measure_preimage hmF.nullMeasurableSet,Measure.prod_apply_symm hmB]
  exact (lintegral_indicator_const hmE _).symm.trans_le (lintegral_mono pt)

private theorem rankMass_transpose (μ : Measure ℝ) [IsProbabilityMeasure μ] (m d : ℕ) (S : Set ℕ) :
    rankMass μ m d S = rankMass μ d m S := by
  let H := RectangularDefect.transpose_preserving μ d m
  unfold rankMass
  rw [←H.measure_preimage ((measurable_rank _ _) (Set.to_countable S).measurableSet).nullMeasurableSet]
  congr 1
  ext A
  change rnk A∈S ↔ Matrix.rank (Matrix.transpose A)∈S
  rw [Matrix.rank_transpose]; rfl

noncomputable def oddMass (μ : Measure ℝ) (n : ℕ) := rankMass μ n n {r | (n-r)%2=1}

theorem singular_le_odd_neighbors (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ≥0∞) (ha : a≤1)
    (atoms : ∀ x : ℝ, μ {x}≤a) (k : ℕ) :
    (1-a)^2 * iidColumns μ k (TieRates.singular k) ≤ (1-a)^2*oddMass μ k+oddMass μ (k+1) := by
  let E := {r : ℕ | r<k ∧ (k-r)%2=0}
  let T := (·+1) '' E
  let U := {r : ℕ | ((k+1)-r)%2=1}
  have one := grow μ a ha atoms k k E T (fun r hr => ⟨hr.1,⟨r,hr,rfl⟩⟩)
  have two := grow μ a ha atoms k (k+1) T U (by
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨h1,h2⟩ := hr
    change (k-r)%2=0 at h2
    change r+1<k+1 ∧ ((k+1)-(r+1+1))%2=1
    omega)
  rw [rankMass_transpose μ (k+1) k T] at one
  have evenBd : (1-a)^2*rankMass μ k k E ≤ oddMass μ (k+1) := by
    rw [pow_two,mul_assoc]
    exact (mul_le_mul_left' one _).trans two
  let O := {r : ℕ | (k-r)%2=1}
  have sub : TieRates.singular k ⊆ (@rnk k k ⁻¹' O)∪(@rnk k k ⁻¹' E) := by
    intro A hA
    have hli : ¬ LinearIndependent ℝ A := fun h => ((Matrix.isUnit_iff_isUnit_det (A : Matrix _ _ ℝ)).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero hA
    have lt : rnk A<k := by
      rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin] at hli
      have bound := Matrix.rank_le_card_height (A : Matrix _ _ ℝ)
      simp only [Fintype.card_fin] at bound
      change Matrix.rank (A : Matrix _ _ ℝ) < k
      rw [Matrix.rank_eq_finrank_span_row] at bound ⊢
      change k≠finrank ℝ (Submodule.span ℝ (range A)) at hli
      change finrank ℝ (Submodule.span ℝ (range A)) ≤ k at bound
      change finrank ℝ (Submodule.span ℝ (range A)) < k
      omega
    change (k-rnk A)%2=1 ∨ rnk A<k ∧ (k-rnk A)%2=0
    omega
  apply le_trans (mul_le_mul_left' ((measure_mono (μ := iidColumns μ k) sub).trans (measure_union_le _ _)) _)
  rw [mul_add]
  exact add_le_add_left evenBd _

/-- Equal-size masks have the true iid square law. Their odd corank contribution
alone bounds the probability of a tie in the original game. -/
theorem equal_masks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0<n) (k : ℕ) :
    ((n.choose k : ℝ≥0∞)^2)*(4*oddMass μ k) ≤
    (2:ℝ≥0∞)^n*(2^n*iidColumns μ n {b | boardValue hn b=0}) := by
  classical
  let P := iidColumns μ n
  let M := (Finset.univ : Finset (Fin n)).powersetCard k
  let O := {b : Board k | (k-rnk b)%2=1}
  have mO : MeasurableSet O := (measurable_rank _ _) (Set.to_countable {r : ℕ | (k-r)%2=1}).measurableSet
  let D := fun (I J : M) => {b : Board n | oddDefect b I J}
  have transfer (I J : M) : MeasurableSet (D I J) ∧ P (D I J)=oddMass μ k := by
    have hi := (Finset.mem_powersetCard.mp I.property).2
    have hj := (Finset.mem_powersetCard.mp J.property).2
    let ri : Fin k ≃ (I.val : Type) := (finCongr hi.symm).trans I.val.equivFin.symm
    let cj : Fin k ≃ (J.val : Type) := (finCongr hj.symm).trans J.val.equivFin.symm
    let cut := fun (b : Board n) (j i : Fin k) => b (cj j).val (ri i).val
    have mp : MeasurePreserving cut P (iidColumns μ k) :=
      TieRates.iid_select_square μ (ri.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)
        (cj.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)
    have eqn : D I J = cut ⁻¹' O := by
      ext b
      change oddDefect b I J ↔ (k-rnk (cut b))%2=1
      have hr : rnk (cut b)=(selectedMatrix b I J).rank :=
        (Matrix.rank_transpose _).symm.trans (Matrix.rank_submatrix (selectedMatrix b I J) ri cj)
      simp [oddDefect,hi,hj,hr]
    rw [eqn]
    exact ⟨mp.measurable mO,mp.measure_preimage mO.nullMeasurableSet⟩
  let f := fun (b : Board n) (I J : Finset (Fin n)) => if oddDefect b I J then (4:ℝ≥0∞) else 0
  let g := fun (I J : M) => (D I J).indicator (fun _ => (4:ℝ≥0∞))
  have gm (I J : M) : Measurable (g I J) := measurable_const.indicator (transfer I J).1
  have pt (b : Board n) : (∑ I : M, ∑ J : M, g I J b) ≤ (∑ I, ∑ J, f b I J) := by
    change (∑ I : M, ∑ J : M, f b I J)≤_
    have sumM (f' : Finset (Fin n) → ℝ≥0∞) : (∑ i : M, f' i.val) ≤ ∑ i, f' i := by
      have hh := Finset.sum_attach M f'
      rw [Finset.attach_eq_univ] at hh
      rw [hh]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact (Finset.sum_le_sum (s := Finset.univ) (fun (I : M) _ => sumM (f b I.val))).trans (sumM fun I => ∑ J, f b I J)
  rw [iid_tie_rank_parity μ sym hn]
  apply le_trans _ (lintegral_mono (μ := P) pt)
  rw [lintegral_finset_sum _ (fun I _ => Finset.measurable_sum _ (fun J _ => gm I J))]
  simp_rw [lintegral_finset_sum _ (fun J _ => gm _ J)]
  have each (I J : M) : (∫⁻ b, g I J b ∂P)=4*oddMass μ k := by
    rw [show (∫⁻ b, g I J b ∂P)=4*P (D I J) from lintegral_indicator_const (transfer I J).1 _,(transfer I J).2]
  simp [each,M,Fintype.card_coe,Finset.card_powersetCard,nsmul_eq_mul,pow_two,mul_assoc]

theorem odd_le_tie (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {k : ℕ} (hk : 0<k) :
    (oddMass μ k).toReal ≤ (k:ℝ)^2*(iidColumns μ (2*k)).real {b | boardValue (by omega) b=0} := by
  let n := 2*k
  haveI : IsProbabilityMeasure (iidColumns μ n) := by unfold iidColumns; infer_instance
  haveI : IsProbabilityMeasure (RectangularBand.iid μ k k) := by unfold RectangularBand.iid; infer_instance
  let B := k.centralBinom
  let O := (oddMass μ k).toReal
  let T := (iidColumns μ n).real {b | boardValue (by dsimp [n]; omega) b=0}
  have hn : 0<n := by dsimp [n]; omega
  have pf := ENNReal.pow_ne_top (n := n) (show (2:ℝ≥0∞)≠∞ by norm_num)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top pf (ENNReal.mul_ne_top pf (measure_ne_top _ _)))
    (equal_masks μ sym hn k)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,ENNReal.toReal_ofNat] at he
  change (B:ℝ)^2*(4*O)≤(2:ℝ)^n*(2^n*T) at he
  have cb : (4:ℝ)^k ≤ 2*(k:ℝ)*B := by exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom k hk
  have s : (2:ℝ)^n=4^k := by dsimp [n]; rw [pow_mul]; norm_num
  have pe : (2:ℝ)^n*(2^n*T)=(4^k)^2*T := by rw [s]; ring
  rw [pe] at he
  have hd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) cb 2) (show 0≤T from measureReal_nonneg)
  have bp : (0:ℝ)<B := by exact_mod_cast Nat.centralBinom_pos k
  change O≤(k:ℝ)^2*T
  apply le_of_mul_le_mul_left (a := (B:ℝ)^2*4) _ (by positivity)
  calc
    _ = (B:ℝ)^2*(4*O) := by ring
    _ ≤ _ := he.trans hd
    _ = _ := by ring

theorem fair_singular_le_ties {k : ℕ} (hk : 0<k) :
    (iidColumns SymmetricEndpoint.fairSigns k).real (TieRates.singular k) ≤
      (k:ℝ)^2*(iidColumns SymmetricEndpoint.fairSigns (2*k)).real {b | boardValue (by omega) b=0} +
      4*((k:ℝ)+1)^2*(iidColumns SymmetricEndpoint.fairSigns (2*(k+1))).real {b | boardValue (by omega) b=0} := by
  let μ := SymmetricEndpoint.fairSigns
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  haveI (i : ℕ) : IsProbabilityMeasure (RectangularBand.iid μ i i) := by dsimp [RectangularBand.iid]; infer_instance
  have atom (x : ℝ) : μ {x} ≤ 1/2 := by
    by_cases h1 : x=1
    · subst x; norm_num [μ,SymmetricEndpoint.fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
    · by_cases h2 : x= -1
      · subst x; norm_num [μ,SymmetricEndpoint.fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
      · have hx := Ne.symm h1
        have hy := Ne.symm h2
        simp [μ,SymmetricEndpoint.fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _),hx,hy]
  have ofn (k : ℕ) : oddMass μ k≠∞ := measure_ne_top (RectangularBand.iid μ k k) _
  have h := singular_le_odd_neighbors μ (1/2) (by norm_num) atom k
  have hf : ((1:ℝ≥0∞)-1/2)^2≠∞ := ENNReal.pow_ne_top ((tsub_le_self : (1:ℝ≥0∞)-1/2≤1).trans_lt ENNReal.one_lt_top).ne
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hf (ofn k),ofn _⟩) h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hf (ofn k)) (ofn _)] at r
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_sub_of_le (show (1:ℝ≥0∞)/2≤1 by norm_num) ENNReal.one_ne_top,
    ENNReal.toReal_one,ENNReal.toReal_div,ENNReal.toReal_ofNat] at r
  have t₁ := odd_le_tie μ SymmetricEndpoint.fairSigns_symmetric hk
  have t₂ := odd_le_tie μ SymmetricEndpoint.fairSigns_symmetric (Nat.succ_pos k)
  push_cast at t₂
  calc
    _ ≤ (oddMass μ k).toReal+4*(oddMass μ (k+1)).toReal := by
      change ((iidColumns μ k) _).toReal ≤ _
      linarith only [r]
    _ ≤ _ := by rw [mul_assoc 4]; exact add_le_add t₁ (mul_le_mul_of_nonneg_left t₂ (by norm_num))

theorem real_singular_comparison (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0) :
    ∃ L>0, ∀ k, (iidColumns μ k).real (TieRates.singular k) ≤
      (oddMass μ k).toReal+L*(oddMass μ (k+1)).toReal := by
  obtain ⟨ha,atoms⟩ := RectangularDefect.symmetric_atom_ceiling μ sym nonzero
  let a := max (μ {0}) (1/2)
  have da : 0<(1-a).toReal := ENNReal.toReal_pos (tsub_pos_of_lt ha).ne'
    ((tsub_le_self : 1-a≤1).trans_lt ENNReal.one_lt_top).ne
  let d := (1-a).toReal^2
  have dp : 0<d := by dsimp [d]; positivity
  refine ⟨1/d,by positivity,fun k => ?_⟩
  haveI (i : ℕ) : IsProbabilityMeasure (RectangularBand.iid μ i i) := by unfold RectangularBand.iid; infer_instance
  have ofn (i : ℕ) : oddMass μ i≠∞ := measure_ne_top (RectangularBand.iid μ i i) _
  have hf : (1-a)^2≠∞ := ENNReal.pow_ne_top ((tsub_le_self : 1-a≤1).trans_lt ENNReal.one_lt_top).ne
  have h := singular_le_odd_neighbors μ a ha.le atoms k
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hf (ofn k),ofn _⟩) h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hf (ofn k)) (ofn _)] at r
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow] at r
  change d * (iidColumns μ k).real (TieRates.singular k) ≤ d*(oddMass μ k).toReal+(oddMass μ (k+1)).toReal at r
  apply le_of_mul_le_mul_left (a := d) _ dp
  exact r.trans_eq (by field_simp; ring)

theorem singularity_of_exponential_ties (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ≠Measure.dirac 0)
    (C c : ℝ) (hC : 0<C) (hc : 0<c)
    (ties : ∀ (n : ℕ) (hn : 0<n), (iidColumns μ n).real
      {b | boardValue hn b=0} ≤ C*exp (-c*n)) :
    ∃ D>0, ∀ (k : ℕ), (iidColumns μ k).real (TieRates.singular k) ≤ D*exp (-c*k) := by
  obtain ⟨A,hA,comparison⟩ := real_singular_comparison μ sym nonzero
  let L := C*(2/c)^2
  have Lpos : 0<L := by dsimp [L]; positivity
  have cost (i : ℕ) (hi : 0 < i) : (oddMass μ i).toReal ≤ L*exp (-c*i) := by
    have conv : (i:ℝ) ≤ (2/c)*exp (c*i/2) := by
      have h := Real.add_one_le_exp (c*(i:ℝ)/2)
      rw [div_mul_eq_mul_div,le_div_iff₀ hc]; linarith
    have top := mul_le_mul (a := (i:ℝ)^2) (pow_le_pow_left₀ (Nat.cast_nonneg i) conv 2)
      (ties (2*i) (by omega)) measureReal_nonneg (sq_nonneg _)
    apply (odd_le_tie μ sym hi).trans (top.trans_eq ?_)
    rw [mul_pow,←Real.exp_nat_mul]
    push_cast
    dsimp [L]
    calc
      _ = (C*(2/c)^2)*(exp (2*(c*i/2))*exp (-c*(2*i))) := by ring
      _ = _ := by rw [←Real.exp_add]; congr 2; ring
  refine ⟨(1+A)*L,by positivity,fun k => ?_⟩
  cases k with
  | zero =>
    have e : TieRates.singular 0=∅ := Set.eq_empty_iff_forall_not_mem.mpr
      (fun b hb => by change Matrix.det (b : Matrix _ _ ℝ)=0 at hb; simp at hb)
    rw [e,measureReal_empty]; positivity
  | succ n =>
    let k := n+1
    have h := cost (k+1) (Nat.succ_pos _)
    have e : exp (-c*((k+1:ℕ):ℝ)) ≤ exp (-c*k) := Real.exp_le_exp.mpr (by push_cast; linarith)
    have h₂ := h.trans (mul_le_mul_of_nonneg_left e Lpos.le)
    exact (comparison k).trans ((add_le_add (cost k (Nat.succ_pos _)) (mul_le_mul_of_nonneg_left h₂ hA.le)).trans_eq (by dsimp [k]; ring))

/-- For fair signs, any exponential upper bound on actual zero-valued games
already implies an exponential upper bound for Bernoulli square singularity. -/
theorem fair_singularity_of_exponential_ties (C c : ℝ) (hC : 0<C) (hc : 0<c)
    (ties : ∀ (n : ℕ) (hn : 0<n), (iidColumns SymmetricEndpoint.fairSigns n).real
      {b | boardValue hn b=0} ≤ C*exp (-c*n)) :
    ∃ D>0, ∀ (k : ℕ) (_ : 0<k), (iidColumns SymmetricEndpoint.fairSigns k).real
      (TieRates.singular k) ≤ D*exp (-c*k) := by
  have nz : SymmetricEndpoint.fairSigns ≠ Measure.dirac 0 := by
    intro H
    have hz := congrArg (fun μ : Measure ℝ => μ {0}) H
    norm_num [SymmetricEndpoint.fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)] at hz
  obtain ⟨D,hD,H⟩ := singularity_of_exponential_ties _ SymmetricEndpoint.fairSigns_symmetric nz C c hC hc ties
  exact ⟨D,hD,fun k _ => H k⟩

/-- For a fixed nondegenerate symmetric iid entry law, exponential decay of
exact ties is equivalent to exponential decay of square singularity. -/
theorem exponential_ties_iff_singularity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0) :
    (∃ c>0, ∃ C>0, ∀ (n : ℕ) (hn : 0<n), (iidColumns μ n).real {b | boardValue hn b=0} ≤
      C*exp (-c*n)) ↔
    (∃ c>0, ∃ C>0, ∀ k : ℕ, (iidColumns μ k).real (TieRates.singular k) ≤ C*exp (-c*k)) := by
  constructor
  · rintro ⟨c,hc,C,hC,H⟩
    exact ⟨c,hc,singularity_of_exponential_ties μ sym nonzero C c hC hc H⟩
  · exact AtomicBridge.tie_exponential_of_singularity μ sym

end GameUniqueness.ReverseTieRank
