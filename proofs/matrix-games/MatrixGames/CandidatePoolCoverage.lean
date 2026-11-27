import MatrixGames.RowDeletedCandidatePools
import MatrixGames.OptimalCoordinateBound
import MatrixGames.RowOutlierConcentration
import MatrixGames.SurplusSupportVariance
import MatrixGames.SymmetricSupportWindow

/-! Exponential probability bookkeeping for the actual iid boards on which
the deleted-data candidate pool contains every recovered optimal basis. -/
namespace GameUniqueness.ReadyGeometry
open Set MeasureTheory Real Filter ActualDeletion ActualSupport FeasibleShape
  RowDeletionExclusion DeletedCandidatePool SupportRange ScoreInversion
open scoped Topology

private abbrev Event := (n : ℕ) → Set (Flat (n+1) (n+1))
private def Rare (μ : Measure ℝ) (E : Event) := ∃ C>0, ∃ c>0, ∀ᶠ n : ℕ in atTop,
  (law μ (n+1) (n+1)).real (E n) ≤ C*exp (-c*(n+1:ℕ))

private theorem Rare.add {μ : Measure ℝ} [IsProbabilityMeasure μ] {E F : Event} (x : Rare μ E)
    (y : Rare μ F) : Rare μ (fun n => E n∪F n) := by
  obtain ⟨C,hC,c,hc,A⟩ := x
  obtain ⟨D,hD,d,hd,B⟩ := y
  refine ⟨C+D,add_pos hC hD,min c d,lt_min hc hd,?_⟩
  filter_upwards [A,B] with n a b
  have inc (s : ℝ) (h : min c d≤s) : exp (-s*(n+1:ℕ)) ≤ exp (-min c d*(n+1:ℕ)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
  exact (measureReal_union_le _ _).trans ((add_le_add
    (a.trans (mul_le_mul_of_nonneg_left (inc c (min_le_left ..)) hC.le))
    (b.trans (mul_le_mul_of_nonneg_left (inc d (min_le_right ..)) hD.le))).trans_eq (add_mul ..).symm)

private theorem value_rare (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) (geom : exclusion μ) (b : ℝ) (hb : 0<b) :
    Rare μ (fun n => {z | (b/sqrt (n+1:ℕ))/4 < |Selector.v (readBoard z)|}) := by
  obtain ⟨C,hC,c,hc,K,hK,a,ha,H⟩ := SmoothedValueShape.raw_tail μ sym h₂ hv geom
  let g := min (b/4) 1
  have hg : 0<g := lt_min (by positivity) zero_lt_one
  let s := min c (a*g^2)
  refine ⟨C+K,add_pos hC hK,s,lt_min hc (mul_pos ha (sq_pos_of_pos hg)),?_⟩
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have roots : Tendsto (fun n : ℕ => sqrt (n+1:ℕ)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0<1/(2:ℝ))).comp grow
  filter_upwards [H,(roots.const_mul_atTop hg).eventually_ge_atTop 8] with n tail big
  let N := n+1
  let t := g*sqrt N
  have sq := sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have nn : 0 < (N:ℝ) := by exact_mod_cast Nat.succ_pos n
  have root := sqrt_pos.mpr nn
  have cap : t≤sqrt N := by simpa [t] using mul_le_mul_of_nonneg_right (min_le_right (b/4) (1:ℝ)) root.le
  have inc : {z : Flat N N | (b/sqrt N)/4< |Selector.v (readBoard z)|} ⊆ {z | t< |scaledValue z|} := by
    intro z hz
    change (b/sqrt N)/4 < |Selector.v (readBoard z)| at hz
    have h : b/4 < |Selector.v (readBoard z)| * sqrt N := (div_lt_iff₀ root).mp (by
      convert hz using 1; ring)
    have h' := mul_lt_mul_of_pos_right ((min_le_left (b/4) 1).trans_lt h) root
    change t< |(N:ℝ)*Selector.v (readBoard z)|
    rw [abs_mul,abs_of_pos nn]
    dsimp only [t]
    nlinarith only [h',congrArg (fun x : ℝ => x * |Selector.v (readBoard z)|) sq]
  have dec (u : ℝ) (hu : s≤u) : exp (-u*N)≤exp (-s*N) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) nn.le)
  have e₂ : exp (-a*t^2)≤exp (-s*N) := by
    apply le_trans _ (dec _ (min_le_right ..))
    dsimp only [t]; rw [mul_pow,sq]; apply le_of_eq; congr 1; ring
  exact ((measureReal_mono (μ:=law μ N N) inc).trans (tail t big cap)).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (by simpa only [N,Nat.cast_add_one] using dec c (min_le_left ..)) hC.le)
    (mul_le_mul_of_nonneg_left e₂ hK.le)).trans_eq (add_mul ..).symm)

theorem ready_boards (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ,x^2 ∂μ) (geom : exclusion μ) (fixed : SurplusSupportVariance.fixedSurplus μ)
    (e η δ : ℝ) (he : 0<e) (hη : 0<η) (hδ : 0<δ) :
    ∃ (D : ℕ) (b B : ℝ) (r : ℕ → ℕ), 0≤b ∧ ∃ C>0, ∃ c>0, ∀ᶠ n : ℕ in atTop, let N := n+1
      1≤r n ∧ (r n:ℝ)≤δ*N ∧ (D:ℝ)≤δ*N ∧ (law μ N N).real
        {z | ¬(ready (r n) D b e η B z ∧ ∀ v p q, RowOptimalAt (readBoard z) v p →
          IsVertex (ColOptimalAt (readBoard z) v) q → (1/4:ℝ)*N ≤ ((support q).card:ℝ))}
        ≤ C*exp (-c*N) := by
  obtain ⟨D,C₀,hC₀,c₀,hc₀,G₀⟩ := fixed
  obtain ⟨b,hb,d,hd,c₁,hc₁,C₁,hC₁,G₁⟩ := RowDeletionExclusion.of_exclusion μ sym geom η hη
  let u := min d δ
  have hu : 0<u := lt_min hd hδ
  let r := fun n : ℕ => ⌊u*(n+1:ℕ)⌋₊
  obtain ⟨B,hB,C₂,hC₂,c₂,hc₂,G₂⟩ := RowOutliers.rare μ u hu
  let f := min (1/2:ℝ) (b/(4*B))
  have posB : 0<B := lt_of_lt_of_le zero_lt_one hB
  have hf : 0<f := lt_min (by norm_num) (div_pos hb (by positivity))
  obtain ⟨C₃,hC₃,c₃,hc₃,G₃⟩ := OptimalCoordinateBound.all_rows μ sym h₂ hv geom f hf
  let v := min (e/2) (1/4:ℝ)
  have hvar := RectangularDefect.ne_dirac_zero_of_second_pos μ hv
  obtain ⟨c₄,hc₄,C₄,hC₄,G₄⟩ := AtomicBridge.general_support_window μ sym hvar v
    (lt_min (half_pos he) (by norm_num))
  let F : Event := fun n => (PerturbedSupportEnvelope.good (n+1) D)ᶜ
  let R : Event := fun n => badAfter n η b ⌊d*(n+1:ℕ)⌋₊
  let T : Event := fun n => reflected ⁻¹' (R n)
  let O : Event := fun n => {z | ∃ i, r n < (outliers z B i).card}
  let M : Event := fun n => {z | ∃ p, RowOptimalAt (readBoard z) (Selector.v (readBoard z)) p ∧
    ∃ i, f≤sqrt (n+1:ℕ)*p i}
  let S : Event := fun n => {z | (smallest z:ℝ)<(1/2-v)*(n+1:ℕ) ∨
    (1/2+v)*(n+1:ℕ)<(largest z:ℝ)}
  let V : Event := fun n => {z | (b/sqrt (n+1:ℕ))/4< |Selector.v (readBoard z)|}
  have aF : Rare μ F := ⟨C₀,hC₀,c₀,hc₀,.of_forall G₀⟩
  have aR : Rare μ R := ⟨C₁,hC₁,c₁,hc₁,by simpa only [R,Nat.cast_add_one] using G₁⟩
  have aT : Rare μ T := by
    obtain ⟨C,hC,c,hc,H⟩ := aR
    refine ⟨C,hC,c,hc,?_⟩
    filter_upwards [H] with n bd
    exact (ENNReal.toReal_mono (measure_ne_top _ _) ((reflected_pres μ _ sym).measure_preimage_le (R n))).trans bd
  have aO : Rare μ O := ⟨C₂,hC₂,c₂,hc₂,(tendsto_add_atTop_nat 1) G₂⟩
  have aM : Rare μ M := ⟨C₃,hC₃,c₃,hc₃,G₃⟩
  have aS : Rare μ S := by
    refine ⟨C₄,hC₄,c₄,hc₄,?_⟩
    filter_upwards [G₄] with n bd
    exact (measureReal_mono (μ:=law μ (n+1) (n+1)) (fun _ hz => Or.inr hz)).trans bd
  have aV : Rare μ V := value_rare μ sym h₂ hv geom b hb
  obtain ⟨C,hC,c,hc,H⟩ := aF.add (aR.add (aT.add (aO.add (aM.add (aS.add aV)))))
  refine ⟨D,b,B,r,hb.le,C,hC,c,hc,?_⟩
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [H,(grow.const_mul_atTop hu).eventually_ge_atTop 1,
    (grow.const_mul_atTop hδ).eventually_ge_atTop (D:ℝ),
    (grow.const_mul_atTop (half_pos he)).eventually_ge_atTop (D:ℝ)] with n h high dδ de
  let N := n+1
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have rr : r n ≤ ⌊d*(N:ℝ)⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left ..) nn)
  refine ⟨Nat.le_floor (by simpa using high),
    (Nat.floor_le (mul_nonneg hu.le nn)).trans (mul_le_mul_of_nonneg_right (min_le_right ..) nn),dδ,?_⟩
  apply (measureReal_mono (μ:=law μ N N) ?_).trans h
  intro z fail
  by_contra no
  have goodF : z∈PerturbedSupportEnvelope.good N D := Classical.byContradiction
    (fun hh => no (Or.inl hh))
  have ok (z' : Flat N N) (hz : z'∉R n) : z'∉badAfter n η b (r n) := by
    rintro ⟨x,hx,en,sep,I,sz,rows⟩
    exact hz ⟨x,hx,en,sep,I,sz.trans rr,rows⟩
  have rows : z∉R n := fun hz => no (Or.inr (Or.inl hz))
  have cols : reflected z∉R n := fun hz => no (Or.inr (Or.inr (Or.inl hz)))
  have outs (i) : (outliers z B i).card ≤ r n := le_of_not_gt (fun hz => no
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hz⟩)))))
  have sm (p) (hp : RowOptimalAt (readBoard z) (Selector.v (readBoard z)) p) (i) :
      sqrt N*p i<f := lt_of_not_ge (fun hz => no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,i,hz⟩))))))
  have win : z∉S n := fun hz => no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))
  have value : |Selector.v (readBoard z)| ≤ (b/sqrt N)/4 := le_of_not_gt
    (fun hz => no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hz)))))))
  have sz (u p q) (hp : RowOptimalAt (readBoard z) u p) (hq : ColOptimalAt (readBoard z) u q) :
      (1/4:ℝ)*N ≤ ((support q).card:ℝ) ∧ (((support q).card+D:ℕ):ℝ) ≤ (1/2+e)*N := by
    obtain ⟨low,up⟩ := mem_interval (b:=z) ⟨u,p,q,hp,hq,Or.inr rfl⟩
    have a : (1/2-v)*N ≤ (smallest z:ℝ) := le_of_not_gt (fun h => win (Or.inl h))
    have f : (largest z:ℝ) ≤ (1/2+v)*N := le_of_not_gt (fun h => win (Or.inr h))
    have l : (smallest z:ℝ) ≤ ((support q).card:ℝ) := Nat.cast_le.mpr low
    have t : ((support q).card:ℝ) ≤ (largest z:ℝ) := Nat.cast_le.mpr up
    change (D:ℝ) ≤ (e/2)*N at de
    push_cast
    constructor
    · nlinarith only [a,l,mul_le_mul_of_nonneg_right (min_le_right (e/2) (1/4:ℝ)) nn]
    · nlinarith only [t,f,de,mul_le_mul_of_nonneg_right (min_le_left (e/2) (1/4:ℝ)) nn]
  apply fail
  refine ⟨⟨ok _ rows,ok _ cols,outs,?_⟩,fun v p q hp hq => (sz v p q hp hq.1).1⟩
  intro v p q hp hq
  have op := Selector.optimal (readBoard z)
  have vv := saddle_value_unique hp hq.1 op.1 op.2
  subst v
  refine ⟨goodF.2 q hq.1,(sz _ p q hp hq.1).2,value,fun i => ?_⟩
  have one : (1:ℝ)≤sqrt N := by
    rw [←sqrt_one]; apply sqrt_le_sqrt; exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have root := zero_lt_one.trans_le one
  have small := sm p hp i
  have massP := hp.1.1 i
  have left := mul_le_mul_of_nonneg_right one massP
  have right := (le_div_iff₀ (show 0<4*B by positivity)).mp (small.le.trans (min_le_right ..))
  refine ⟨by linarith only [left,small,min_le_left (1/2:ℝ) (b/(4*B))],?_⟩
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  apply (le_div_iff₀ root).mpr
  nlinarith only [right]

end GameUniqueness.ReadyGeometry
