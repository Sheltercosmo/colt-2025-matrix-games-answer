import MatrixGames.FairSignConstraintSurplus
import MatrixGames.MixedLawSupportRange
import MatrixGames.AtomicSmallSupportWitness

/-! A single random interval for the two complete optimal faces of a
fair-sign game and other symmetric endpoint laws. -/
namespace GameUniqueness.AtomicBridge
open Set Filter MeasureTheory SupportRange
open scoped Classical Topology

/-- An integer excess strictly below the real threshold is bounded by
the ceiling minus one, with natural subtraction at the smallest sizes. -/
noncomputable def discreteGapBound (N : ℕ) := ⌈4*(Real.log 8+1)*N/Real.log N⌉₊-1

private theorem gap_small (h : ℝ) (hh : 0<h) :
    ∀ᶠ N : ℕ in atTop, (discreteGapBound N:ℝ) ≤ h*N := by
  have grow := tendsto_natCast_atTop_atTop (R := ℝ)
  let D := 4*(Real.log 8+1)
  have hD : 0<D := by dsimp [D]; positivity
  filter_upwards [(Real.tendsto_log_atTop.comp grow).eventually_ge_atTop (2*D/h),
    grow.eventually_ge_atTop (2/h),eventually_ge_atTop 2] with N hl hn hN
  have pos := Real.log_pos (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega))
  change 2*D/h ≤ Real.log N at hl
  have h' := (div_le_iff₀ hh).mp hl
  have h'' := (div_le_iff₀ hh).mp hn
  have e : D*N/Real.log N ≤ h/2*N := by
    apply (div_le_iff₀ pos).mpr
    nlinarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg N)]
  have up := Nat.ceil_lt_add_one (show 0 ≤ D*N/Real.log N by positivity)
  apply (Nat.cast_le (α := ℝ).mpr (Nat.sub_le ⌈D*N/Real.log N⌉₊ 1)).trans
  linarith

private theorem long_le {N : ℕ} (a : ℝ) : largeGap N (discreteGapBound N) a ⊆
    longDiscreteGap N a (4*(Real.log 8+1)*N/Real.log N) := by
  rintro A ⟨v,p,q,hp,hq,hg,ht⟩
  refine ⟨v,p,q,hp,hq,ht,(Nat.le_ceil _).trans ?_⟩
  unfold discreteGapBound at hg
  exact_mod_cast (show ⌈4*(Real.log 8+1)*N/Real.log N⌉₊ ≤ (tightRows A v q).card-(support q).card by omega)

private theorem whole_faces {N : ℕ} [Nonempty (Fin N)] {h ε : ℝ}
    (hh : 0<h) (hε : 4*h≤ε) (hmax : h≤1/8) {z : Board N}
    (smallG : (discreteGapBound N:ℝ) ≤ h*N)
    (hw : z ∈ TightFace.witness N ⌈(1/2-h)*N⌉₊)
    (sm : z ∈ PoissonBridge.smallPair N ⌊(1/2+h)*N⌋₊)
    (cg : (fun i j => z (i,j)) ∉ largeGap N (discreteGapBound N) (1/4))
    (rg : dual (fun i j => z (i,j)) ∉ largeGap N (discreteGapBound N) (1/4)) :
    largest z ≤ smallest z + 2*discreteGapBound N ∧
      (1/2-ε)*N ≤ smallest z ∧ (largest z:ℝ) ≤ (1/2+ε)*N := by
  let A := fun i j => z (i,j)
  let G := discreteGapBound N
  have width := MixedSupportRange.width_on_witness
    (smallG.trans (mul_le_mul_of_nonneg_right (show h ≤ 1/2-h-1/4 by linarith) (Nat.cast_nonneg N)))
    (show (1/4:ℝ)≤1/2-h by linarith) hw cg rg
  have wr : (largest z:ℝ) ≤ (smallest z:ℝ) + 2*(G:ℝ) := by exact_mod_cast width
  obtain ⟨v,p,q,hp,hq,t,_⟩ := hw
  obtain ⟨q',vert,ts,_⟩ := TightFace.col_vertex_of_face hq
  have t' : (1/2-h)*(N:ℝ) ≤ ((tightRows A v q').card:ℝ) :=
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr t)).trans (Nat.cast_le.mpr (Finset.card_le_card ts))
  have ta : (1/4:ℝ)*N ≤ ((tightRows A v q').card:ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith : (1/4:ℝ) ≤ 1/2-h) (Nat.cast_nonneg N)).trans t'
  have e : (tightRows A v q').card ≤ (support q').card+G :=
    le_of_not_gt (fun d => cg ⟨v,p,q',hp,vert,d,ta⟩)
  have eqr : ((tightRows A v q').card:ℝ) ≤ ((support q').card:ℝ)+G := by exact_mod_cast e
  have top : ((support q').card:ℝ) ≤ (largest z:ℝ) := Nat.cast_le.mpr
    (mem_interval (b := z) ⟨v,p,q',hp,vert.1,Or.inr rfl⟩).2
  obtain ⟨v',p',q'',hp',hq',sm',_⟩ := sm
  have low : (smallest z:ℝ) ≤ (1/2+h)*N := (Nat.cast_le.mpr
    ((mem_interval (b := z) ⟨v',p',q'',hp',hq',Or.inl rfl⟩).1.trans sm')).trans
    (Nat.floor_le (mul_nonneg (by positivity) (Nat.cast_nonneg _)))
  refine ⟨width,?_,?_⟩ <;> change (G:ℝ)≤h*N at smallG
  · nlinarith [mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg N)]
  · nlinarith [mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg N),
      mul_nonneg hh.le (Nat.cast_nonneg N)]

/-- The actual minimum and maximum support sizes, over every optimal
strategy of either player, lie in the requested relative window and have
width at most twice the explicit integer gap, outside exponentially small
probability. -/
theorem support_window_of_longGap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (long : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (iidColumns μ N).real (longDiscreteGap N (1/4) (4*(Real.log 8+1)*N/Real.log N)) ≤ C*Real.exp (-c*N))
    (ε : ℝ) (he : 0<ε) : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let N := n+1
      (Measure.pi (fun _ : Fin N × Fin N => μ)).real
        {z | smallest z + 2*discreteGapBound N < largest z ∨ (smallest z:ℝ) < (1/2-ε)*N ∨
          (1/2+ε)*N < (largest z:ℝ)} ≤ C*Real.exp (-c*N) := by
  let h := min (ε/4) (1/8)
  have hh : 0 < h := lt_min (by positivity) (by norm_num)
  have hm : h≤1/8 := min_le_right _ _
  have he' : 4*h≤ε := by linarith [min_le_left (ε/4) (1/8:ℝ)]
  let d := h^2/16
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨c,hc,C,hC,H⟩ := long
  refine ⟨min c d,lt_min hc hd,8*Real.exp (1/4)+2*C,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1) H,(tendsto_add_atTop_nat 1) (gap_small h hh)] with n hl hg
  let N := n+1
  let P := Measure.pi fun _ : Fin N × Fin N => μ
  letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  let W := TightFace.witness N ⌈(1/2-h)*N⌉₊
  let S := PoissonBridge.smallPair N ⌊(1/2+h)*N⌋₊
  let E := {z : Board N | smallest z + 2*discreteGapBound N < largest z ∨ (smallest z:ℝ) < (1/2-ε)*N ∨
    (1/2+ε)*N < (largest z:ℝ)}
  have det (z : Board N) (hz : z ∈ W∩S) (cg : (fun i j => z (i,j)) ∉ largeGap N (discreteGapBound N) (1/4))
      (rg : dual (fun i j => z (i,j)) ∉ largeGap N (discreteGapBound N) (1/4)) : z ∉ E := by
    obtain ⟨w,l,u⟩ := whole_faces hh he' hm hg hz.1 hz.2 cg rg
    exact fun h => h.elim (not_lt_of_ge w) (fun du => du.elim (not_lt_of_ge l) (not_lt_of_ge u))
  have bd := MixedUniqueness.two_sided_bound μ sym N E (W∩S) _ det
  have hw := SmoothedTightWitness.iid_tight_witness μ sym N (Nat.succ_pos n) (1/2-h) (by linarith) (by linarith)
  have hs := PoissonBridge.iid_smallPair μ sym N (Nat.succ_pos n) h hh (by linarith)
  have hw' : P.real Wᶜ ≤ 4*Real.exp (1/4-(N:ℝ)*h^2/16) := by
    simpa only [sub_sub_cancel] using hw
  have hws : P.real (W∩S)ᶜ ≤ 4*Real.exp (1/4-(N:ℝ)*h^2/16)+4*Real.exp (1/4-(N:ℝ)*h^2/16) := by
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add hw' hs)
  let z := Real.exp (-(min c d)*N)
  have small : Real.exp (1/4-(N:ℝ)*h^2/16) ≤ Real.exp (1/4)*z := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (min_le_right c d) (Nat.cast_nonneg N)
    dsimp [d] at h
    linarith
  have big : Real.exp (-c*N) ≤ z := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg N))
  have rows := (measureReal_mono (μ := iidColumns μ N) (long_le (N := N) (1/4))
    (measure_ne_top _ _)).trans hl
  change P.real E ≤ (8*Real.exp (1/4)+2*C)*z
  apply (bd.trans (add_le_add hws (mul_le_mul_of_nonneg_left rows zero_le_two))).trans
  nlinarith only [small,mul_le_mul_of_nonneg_left big hC.le]

theorem endpoint_support_window (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h0 : μ {0}=0) (b : ℝ)
    (hb : ∀ᵐ x ∂μ, x≤b) (hp : 0<μ.real {b}) (hp' : μ.real {b}<1) (ε : ℝ) (he : 0<ε) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, let N := n+1
      (Measure.pi (fun _ : Fin N × Fin N => μ)).real
        {z | smallest z + 2*discreteGapBound N < largest z ∨ (smallest z:ℝ) < (1/2-ε)*N ∨
          (1/2+ε)*N < (largest z:ℝ)} ≤ C*Real.exp (-c*N) :=
  support_window_of_longGap μ sym (longGap_log_endpoint μ sym h0 b hb hp hp' _ (by norm_num)) ε he

theorem fairSigns_support_window (ε : ℝ) (he : 0<ε) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, let N := n+1
      (Measure.pi (fun _ : Fin N × Fin N => SymmetricEndpoint.fairSigns)).real
        {z | smallest z + 2*discreteGapBound N < largest z ∨ (smallest z:ℝ) < (1/2-ε)*N ∨
          (1/2+ε)*N < (largest z:ℝ)} ≤ C*Real.exp (-c*N) :=
  support_window_of_longGap _ SymmetricEndpoint.fairSigns_symmetric (fairSigns_longGap _ (by norm_num)) ε he

end GameUniqueness.AtomicBridge
