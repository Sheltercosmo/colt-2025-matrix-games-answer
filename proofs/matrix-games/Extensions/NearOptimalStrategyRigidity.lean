import MatrixGames.OptimalWeightTransport

/-! The shape and labelled stability of approximate optimal strategies in square matrix games.
The entry law is symmetric about zero with finite, positive variance. All payoff thresholds
may depend on the entry law and the requested accuracy. -/
namespace GameUniqueness.NearOptimalStrategy

open Real Filter Set MeasureTheory ProbabilityTheory ActualDeletion ActualSupport ScoreInversion
  ValueFromShape Residual
open scoped Topology BigOperators

/-- Feasibility within a common payoff tolerance for either player. -/
def near {N : ℕ} (z : Flat N N) (slack : ℝ) (w : Fin N → ℝ) : Prop :=
  RowOptimalAt (readBoard z) (Selector.v (readBoard z) - slack) w ∨
  ColOptimalAt (readBoard z) (Selector.v (readBoard z) + slack) w

/-- Exponential exclusion of approximate optimizers with atypical normalized direction. -/
theorem direction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0 < ∫ x : ℝ, x^2 ∂μ) (geom : FeasibleShape.exclusion μ) (η : ℝ) (hη : 0 < η) :
    ∃ b > 0, ∃ C > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real
      {z | ∃ w, near z (b / sqrt (n+1:ℕ)) w ∧ ¬Close w η} ≤ C*exp (-c*(n+1)) := by
  obtain ⟨b,hb,c,hc,C,hC,H⟩ := geom η hη
  obtain ⟨K,hK,e,he,L,hL,a,ha,tail⟩ := SmoothedValueShape.raw_tail μ sym h₂ hv geom
  let g := min (b/2) 1
  have hg : 0<g := lt_min (half_pos hb) zero_lt_one
  let d := min (min c e) (a*g^2)
  have hd : 0<d := lt_min (lt_min hc he) (mul_pos ha (sq_pos_of_pos hg))
  refine ⟨g,hg,2*C+K+L,by positivity,d,hd,?_⟩
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have roots : Tendsto (fun n : ℕ => sqrt (n+1:ℕ)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp grow
  filter_upwards [H,tail,(roots.const_mul_atTop hg).eventually_ge_atTop 8] with n bad val large
  let N := n+1
  let P := law μ N N
  let S := FeasibleShape.bad n η b
  let t := g*sqrt N
  let T := {z : Flat N N | t < |scaledValue z|}
  have sq := sq_sqrt (Nat.cast_nonneg N : (0:ℝ)≤N)
  have cap : t≤sqrt N := by
    simpa [t] using mul_le_mul_of_nonneg_right (min_le_right (b/2) 1) (sqrt_nonneg (N:ℝ))
  have cutoff (w : Fin N → ℝ) (h : IsStrategy w) {v : ℝ} (small : (N:ℝ)*v≤2*t) :
      v ≤ b*Residual.length₂ w := by
    have hs : 0<sqrt N := sqrt_pos.mpr (by positivity)
    have bound := mul_le_mul_of_nonneg_left (FeasibleShape.norm_floor w h) (mul_nonneg hb.le hs.le)
    apply le_of_mul_le_mul_left _ (by positivity : 0<(N:ℝ))
    have base : 2*t ≤ b*sqrt N := by
      change 2*(g*sqrt N) ≤ b*sqrt N
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp [g]; linarith [min_le_left (b/2) (1:ℝ)]) hs.le
    calc _ ≤ 2*t := small
         _ ≤ b*sqrt N := base
         _ ≤ (b*sqrt N)*(sqrt N*Residual.length₂ w) := by simpa only [mul_one] using bound
         _ = _ := by linear_combination b*Residual.length₂ w*sq

  have slack : (N:ℝ)*(g/sqrt N)=t := by
    change (N:ℝ)*(g/sqrt N)=g*sqrt N
    field_simp [(sqrt_pos.mpr (by positivity : 0 < (N:ℝ))).ne']
    nlinarith only [congrArg (fun x : ℝ => g*x) sq]
  have cover : {z : Flat N N | ∃ w, near z (g / sqrt N) w ∧ ¬Close w η} ⊆
      (S∪FeasibleShape.reflected ⁻¹' S) ∪ T := by
    rintro z ⟨w,hw,badDir⟩
    by_contra no
    have col : z∉S := fun u => no (Or.inl (Or.inl u))
    have row : FeasibleShape.reflected z∉S := fun u => no (Or.inl (Or.inr u))
    have v := le_of_not_gt (fun (h : t < |scaledValue z|) => no (Or.inr h))
    apply badDir
    rcases hw with left | right
    · have h := FeasibleShape.reflected_row left
      apply FeasibleShape.recover hη row h (cutoff w h.1 ?_)
      have value : -(N:ℝ)*Selector.v (readBoard z) ≤ t := by
        simpa only [scaledValue,neg_mul] using (neg_le_abs (scaledValue z)).trans v
      linarith only [value,slack]
    · apply FeasibleShape.recover hη col right (cutoff w right.1 ?_)
      have value : (N:ℝ)*Selector.v (readBoard z) ≤ t := (le_abs_self _).trans v
      linarith only [value,slack]
  have refP : P.real (FeasibleShape.reflected ⁻¹' S) ≤ P.real S :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((FeasibleShape.reflected_pres μ N sym).measure_preimage_le S)
  have re (r : ℝ) (h : d≤r) : exp (-r*(N:ℝ)) ≤ exp (-d*(N:ℝ)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
  have rb := mul_le_mul_of_nonneg_left (re _ ((min_le_left ..).trans (min_le_left c e))) hC.le
  have bad' : P.real S ≤ C*exp (-d*(N:ℝ)) :=
    (show P.real S ≤ C*exp (-c*(N:ℝ)) by simpa [N,S,P] using bad).trans rb
  have vl := val t large cap
  have eqn : -a*t^2= -(a*g^2)*(N:ℝ) := by dsimp only [t]; rw [mul_pow,sq]; ring
  rw [eqn] at vl
  have co : P.real T ≤ (K+L)*exp (-d*(N:ℝ)) := by
    have u := mul_le_mul_of_nonneg_left (re _ ((min_le_left ..).trans (min_le_right c e))) hK.le
    have v := mul_le_mul_of_nonneg_left (re _ (min_le_right (min c e) _)) hL.le
    apply (show P.real T≤K*exp (-e*(N:ℝ))+L*exp (-(a*g^2)*(N:ℝ)) by simpa [P,T,N] using vl).trans
    rw [add_mul]; exact add_le_add u v
  have h := (measureReal_mono (μ:=P) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add bad' (refP.trans bad'))) co))
  apply h.trans_eq
  simp only [N,Nat.cast_add,Nat.cast_one]
  ring

/-- Simultaneous concentration of the inverse participation ratio's denominator. -/
theorem energy_concentration (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0 < σ) (var : (∫ x : ℝ, x^2 ∂μ) = σ^2) (ε : ℝ) (hε : 0 < ε) :
    ∃ b > 0, ∃ C > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real
      {z | ∃ w, near z (b / sqrt (n+1:ℕ)) w ∧ ε ≤ |(n+1:ℕ)*energy w-π|}
      ≤ C*exp (-c*(n+1)) := by
  obtain ⟨η,hη,en⟩ := DeletedFeasibleGeometry.energy_of_close ε hε
  obtain ⟨b,hb,C,hC,c,hc,H⟩ := direction μ sym h₂ (var ▸ sq_pos_of_pos hσ)
    (FiniteVarianceGeometry.exclusion μ sym h₂ σ hσ var) η hη
  refine ⟨b,hb,C,hC,c,hc,?_⟩
  filter_upwards [H] with n h
  apply (measureReal_mono (μ := law μ (n+1) (n+1)) ?_).trans h
  rintro z ⟨w,hw,large⟩
  exact ⟨w,hw,fun cl => (not_lt.mpr large) (en _ (Nat.succ_pos n) w cl)⟩

/-- Two strategies satisfying the payoff guarantee for the same player. -/
def samePlayer {N : ℕ} (z : Flat N N) (slack : ℝ) (x y : Fin N → ℝ) : Prop :=
  (RowOptimalAt (readBoard z) (Selector.v (readBoard z) - slack) x ∧
   RowOptimalAt (readBoard z) (Selector.v (readBoard z) - slack) y) ∨
  (ColOptimalAt (readBoard z) (Selector.v (readBoard z) + slack) x ∧
   ColOptimalAt (readBoard z) (Selector.v (readBoard z) + slack) y)

private theorem midpoint_mem {N : ℕ} {z : Flat N N} {s : ℝ} {x y : Fin N → ℝ}
    (h : samePlayer z s x y) :
    near z s x ∧ near z s y ∧ near z s (DeletedFeasibleGeometry.mid x y) := by
  let m := DeletedFeasibleGeometry.mid x y
  have strat (hx : IsStrategy x) (hy : IsStrategy y) : IsStrategy m := by
    refine ⟨fun i => div_nonneg (add_nonneg (hx.1 i) (hy.1 i)) (by norm_num),?_⟩
    simp [m, DeletedFeasibleGeometry.mid, ← Finset.sum_div, Finset.sum_add_distrib, hx.2, hy.2]
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · refine ⟨Or.inl hx,Or.inl hy,Or.inl ⟨strat hx.1 hy.1,fun j => ?_⟩⟩
    have e : colPay (readBoard z) m j = (colPay (readBoard z) x j + colPay (readBoard z) y j)/2 := by
      simp only [colPay, m, DeletedFeasibleGeometry.mid, div_mul_eq_mul_div, add_mul,
        ← Finset.sum_div, Finset.sum_add_distrib]
    change _ ≤ colPay (readBoard z) m j
    rw [e]
    linarith only [hx.2 j,hy.2 j]
  · refine ⟨Or.inr hx,Or.inr hy,Or.inr ⟨strat hx.1 hy.1,fun i => ?_⟩⟩
    have e : rowPay (readBoard z) m i = (rowPay (readBoard z) x i + rowPay (readBoard z) y i)/2 := by
      simp only [rowPay, m, DeletedFeasibleGeometry.mid, mul_div_assoc', mul_add,
        ← Finset.sum_div, Finset.sum_add_distrib]
    change rowPay (readBoard z) m i ≤ _
    rw [e]
    linarith only [hx.2 i,hy.2 i]

/-- On the original action labels, each player's approximate optimal set has
small squared Euclidean diameter at scale N. -/
theorem labelled_diameter (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0 < σ) (var : (∫ x : ℝ, x^2 ∂μ) = σ^2) (ε : ℝ) (hε : 0 < ε) :
    ∃ b > 0, ∃ C > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real
      {z | ∃ x y, samePlayer z (b / sqrt (n+1:ℕ)) x y ∧ ε ≤ (n+1:ℕ)*energy (x-y)}
      ≤ C*exp (-c*(n+1)) := by
  obtain ⟨b,hb,C,hC,c,hc,H⟩ := energy_concentration μ sym h₂ σ hσ var (ε/8) (by positivity)
  refine ⟨b,hb,C,hC,c,hc,?_⟩
  filter_upwards [H] with n h
  apply (measureReal_mono (μ := law μ (n+1) (n+1)) ?_).trans h
  rintro z ⟨x,y,pair,large⟩
  by_contra outside
  have band (w) (hw : near z (b / sqrt (n+1:ℕ)) w) : |(n+1:ℕ)*energy w-π| < ε/8 :=
    lt_of_not_ge (fun h => outside ⟨w,hw,h⟩)
  obtain ⟨hx,hy,hm⟩ := midpoint_mem pair
  have xx := (abs_lt.mp (band _ hx)).2
  have yy := (abs_lt.mp (band _ hy)).2
  have mm := (abs_lt.mp (band _ hm)).1
  have identity : energy (x-y) + 4*energy (DeletedFeasibleGeometry.mid x y) =
      2*(energy x+energy y) := by
    simp only [energy,DeletedFeasibleGeometry.mid,Pi.sub_apply,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  nlinarith only [congrArg (fun t : ℝ => ((n+1:ℕ):ℝ)*t) identity,xx,yy,mm,large]

/-- Transfer a coupling to a second strategy using their common action labels. -/
theorem transfer_coupling {N : ℕ} (x y : Fin N → ℝ) {ε : ℝ}
    (prox : (N:ℝ)*energy (x-y) ≤ (ε/2)^2) (hy : SimplexTransport.close y (ε/2)) :
    SimplexTransport.close x ε := by
  obtain ⟨P,idx,gauss,cost⟩ := hy
  let μ : Measure (Fin N × ℝ) := P
  let X := fun t : Fin N × ℝ => (N:ℝ)*x t.1
  let Y := fun t : Fin N × ℝ => (N:ℝ)*y t.1
  let Z := fun t : Fin N × ℝ => SimplexTransport.target t.2
  have px : MeasurePreserving Prod.fst μ (μ.map Prod.fst) := ⟨measurable_fst,rfl⟩
  have pz : MeasurePreserving Prod.snd μ (gaussianReal 0 1) := ⟨measurable_snd,gauss⟩
  have labels (w : Fin N → ℝ) : MemLp (fun t : Fin N × ℝ => (N:ℝ)*w t.1) 2 μ := by
    let f := fun i : Fin N => (N:ℝ)*w i
    have h : MemLp f 2 (μ.map Prod.fst) :=
      (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2 Integrable.of_finite
    exact h.comp_measurePreserving px
  have targetMem : MemLp Z 2 μ := by
    have m : Measurable SimplexTransport.target := by unfold SimplexTransport.target; fun_prop
    suffices h : MemLp SimplexTransport.target 2 (gaussianReal 0 1) from h.comp_measurePreserving pz
    apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).2
    let g := fun z : ℝ => (max (-z) 0)^2
    have gm : Measurable g := by dsimp [g]; fun_prop
    have h : Integrable (g ∘ Neg.neg) (gaussianReal 0 1) :=
      (GaussianBridge.gaussian_neg.integrable_comp gm.aestronglyMeasurable).2 GaussianBridge.negative_square.1
    simpa only [SimplexTransport.target,mul_pow,sq_sqrt (by positivity : 0≤2*π),
      g,Function.comp_apply,neg_neg] using h.const_mul (2*π)
  have ix : MemLp X 2 μ := labels x
  have iy : MemLp Y 2 μ := labels y
  have idiff : (∫ t, (X t-Y t)^2 ∂μ) = (N:ℝ)*energy (x-y) := by
    let f := fun i : Fin N => ((N:ℝ)*x i-(N:ℝ)*y i)^2
    change (∫ t : Fin N × ℝ, f t.1 ∂μ)=_
    rw [← integral_map (f:=f) measurable_fst.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
      integral_fintype _ Integrable.of_finite]
    have term (i : Fin N) : (N:ℝ)⁻¹*f i = N*((x-y) i)^2 := by
      have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
      dsimp [f]; field_simp [hn]; ring
    simp only [μ,idx,smul_eq_mul,term,←Finset.mul_sum,energy]
  have a : Integrable (fun t => (X t-Y t)^2) μ := (ix.sub iy).integrable_sq
  have b : Integrable (fun t => (Y t-Z t)^2) μ := (iy.sub targetMem).integrable_sq
  have h := integral_mono (μ:=μ) (f:=fun t => (X t-Z t)^2)
    (g:=fun t => 2*(X t-Y t)^2+2*(Y t-Z t)^2)
    (ix.sub targetMem).integrable_sq ((a.const_mul 2).add (b.const_mul 2))
    (fun t => by
      change (X t-Z t)^2 ≤ 2*(X t-Y t)^2+2*(Y t-Z t)^2
      nlinarith only [sq_nonneg (X t-2*Y t+Z t)])
  change (∫ t, (X t-Z t)^2 ∂μ) ≤ (∫ t, 2*(X t-Y t)^2+2*(Y t-Z t)^2 ∂μ) at h
  rw [integral_add (a.const_mul 2) (b.const_mul 2), integral_const_mul,
    integral_const_mul, idiff] at h
  change (∫ t, (Y t-Z t)^2 ∂μ) ≤ (ε/2)^2 at cost
  refine ⟨P,idx,gauss,?_⟩
  change (∫ t, (X t-Z t)^2 ∂μ) ≤ ε^2
  linarith only [h,prox,cost]

/-- The empirical simplex weights of every approximate optimizer admit a
quadratic coupling to the rectified Gaussian of mean one. -/
theorem quadratic_transport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0 < σ) (var : (∫ x : ℝ, x^2 ∂μ) = σ^2) (ε : ℝ) (hε : 0 < ε) :
    ∃ b > 0, ∃ C > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real
      {z | ∃ w, near z (b / sqrt (n+1:ℕ)) w ∧ ¬SimplexTransport.close w ε}
      ≤ C*exp (-c*(n+1)) := by
  obtain ⟨b,hb,C,hC,c,hc,H⟩ := labelled_diameter μ sym h₂ σ hσ var ((ε/2)^2) (by positivity)
  obtain ⟨D,hD,d,hd,J⟩ := SimplexTransport.all μ sym h₂ σ hσ var (ε/2) (half_pos hε)
  refine ⟨b,hb,C+D,add_pos hC hD,min c d,lt_min hc hd,?_⟩
  filter_upwards [H,J] with n diam tr
  let N := n+1
  let P := law μ N N
  let s := b/sqrt N
  have hs : 0 ≤ s := div_nonneg hb.le (sqrt_nonneg _)
  let B := {z : Flat N N | ∃ x y, samePlayer z s x y ∧ (ε/2)^2 ≤ (N:ℝ)*energy (x-y)}
  let E := {z : Flat N N | ∃ w, (RowOptimalAt (readBoard z) (Selector.v (readBoard z)) w ∨
    ColOptimalAt (readBoard z) (Selector.v (readBoard z)) w) ∧ ¬SimplexTransport.close w (ε/2)}
  have cover : {z : Flat N N | ∃ w, near z s w ∧ ¬SimplexTransport.close w ε} ⊆ B ∪ E := by
    rintro z ⟨w,hw,bad⟩
    by_contra outside
    have small (x y) (hxy : samePlayer z s x y) : (N:ℝ)*energy (x-y) < (ε/2)^2 :=
      lt_of_not_ge (fun h => outside (Or.inl ⟨x,y,hxy,h⟩))
    let A := readBoard z
    obtain ⟨hp,hq⟩ := Selector.optimal A
    apply bad
    rcases hw with row | col
    · have weak : RowOptimalAt A (Selector.v A - s) (Selector.p A) :=
        ⟨hp.1,fun j => (sub_le_self _ hs).trans (hp.2 j)⟩
      apply transfer_coupling w (Selector.p A) (small _ _ (Or.inl ⟨row,weak⟩)).le
      exact Classical.byContradiction (fun h => outside (Or.inr ⟨_,Or.inl hp,h⟩))
    · have weak : ColOptimalAt A (Selector.v A + s) (Selector.q A) :=
        ⟨hq.1,fun i => (hq.2 i).trans (le_add_of_nonneg_right hs)⟩
      apply transfer_coupling w (Selector.q A) (small _ _ (Or.inr ⟨col,weak⟩)).le
      exact Classical.byContradiction (fun h => outside (Or.inr ⟨_,Or.inr hq,h⟩))
  have decay (r : ℝ) (hr : min c d ≤ r) :
      exp (-r*(n+1)) ≤ exp (-(min c d)*(n+1:ℝ)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (by positivity))
  apply ((measureReal_mono (μ:=P) cover).trans (measureReal_union_le _ _)).trans
  rw [add_mul]
  exact add_le_add (diam.trans (mul_le_mul_of_nonneg_left (decay c (min_le_left ..)) hC.le))
    (tr.trans (mul_le_mul_of_nonneg_left (decay d (min_le_right ..)) hD.le))

/-- Enlarging the payoff tolerance preserves either player's guarantee. -/
theorem near_mono {N : ℕ} {z : Flat N N} {x : Fin N → ℝ} {s t : ℝ}
    (hst : s ≤ t) (h : near z s x) : near z t x := by
  rcases h with left | right
  · exact Or.inl ⟨left.1,fun j => (sub_le_sub_left hst _).trans (left.2 j)⟩
  · exact Or.inr ⟨right.1,fun i => (right.2 i).trans (add_le_add_left hst _)⟩

private theorem convergence_of_tolerance_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (B : (N : ℕ) → ℝ → Set (Flat N N)) (mono : ∀ N, Monotone (B N))
    (s : ℕ → ℝ) (rate : Tendsto (fun N : ℕ => s N * sqrt N) atTop (𝓝 0))
    (rare : ∃ b > 0, ∃ C > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real
      (B (n+1) (b / sqrt (n+1:ℕ))) ≤ C*exp (-c*(n+1))) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real (B (n+1) (s (n+1)))) atTop (𝓝 0) := by
  obtain ⟨b,hb,C,hC,c,hc,H⟩ := rare
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have decay : Tendsto (fun n : ℕ => C*exp (-c*(n+1))) atTop (𝓝 0) := by
    simpa [Function.comp_def,neg_mul] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (grow.const_mul_atTop hc)).const_mul C
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ decay
  filter_upwards [H,(rate.comp (tendsto_add_atTop_nat 1)).eventually_le_const hb] with n bound small
  apply (measureReal_mono (μ := law μ (n+1) (n+1)) (mono _ ?_)).trans bound
  exact (le_div_iff₀ (sqrt_pos.mpr (by positivity : 0 < ((n+1:ℕ):ℝ)))).2 small

/-- Uniform empirical quadratic-transport convergence for every payoff
tolerance sequence of order little-o of the inverse square root of dimension. -/
theorem vanishing_slack_transport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0 < σ) (var : (∫ x : ℝ, x^2 ∂μ) = σ^2)
    (s : ℕ → ℝ) (rate : Tendsto (fun N : ℕ => s N * sqrt N) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real
      {z | ∃ w, near z (s (n+1)) w ∧ ¬SimplexTransport.close w ε}) atTop (𝓝 0) := by
  apply convergence_of_tolerance_bound μ (fun _ t => {z | ∃ w, near z t w ∧ ¬SimplexTransport.close w ε})
    _ s rate (quadratic_transport μ sym h₂ σ hσ var ε hε)
  rintro N s t hst z ⟨w,hw,bad⟩
  exact ⟨w,near_mono hst hw,bad⟩

/-- Convergence of the same-player labelwise diameter for every subcritical
payoff tolerance sequence. -/
theorem vanishing_slack_diameter (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0 < σ) (var : (∫ x : ℝ, x^2 ∂μ) = σ^2)
    (s : ℕ → ℝ) (rate : Tendsto (fun N : ℕ => s N * sqrt N) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real
      {z | ∃ x y, samePlayer z (s (n+1)) x y ∧ ε ≤ (n+1:ℕ)*energy (x-y)}) atTop (𝓝 0) := by
  apply convergence_of_tolerance_bound μ
    (fun N t => {z | ∃ x y, samePlayer z t x y ∧ ε ≤ (N:ℝ)*energy (x-y)})
    _ s rate (labelled_diameter μ sym h₂ σ hσ var ε hε)
  rintro N s t hst z ⟨x,y,hxy,bad⟩
  refine ⟨x,y,?_,bad⟩
  rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact Or.inl ⟨⟨hx.1, fun j => (sub_le_sub_left hst _).trans (hx.2 j)⟩,
      ⟨hy.1, fun j => (sub_le_sub_left hst _).trans (hy.2 j)⟩⟩
  · exact Or.inr ⟨⟨hx.1, fun i => (hx.2 i).trans (add_le_add_left hst _)⟩,
      ⟨hy.1, fun i => (hy.2 i).trans (add_le_add_left hst _)⟩⟩

/-- Uniform convergence of the scaled strategy energy for subcritical slack. -/
theorem vanishing_slack_energy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0 < σ) (var : (∫ x : ℝ, x^2 ∂μ) = σ^2)
    (s : ℕ → ℝ) (rate : Tendsto (fun N : ℕ => s N * sqrt N) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real
      {z | ∃ w, near z (s (n+1)) w ∧ ε ≤ |(n+1:ℕ)*energy w-π|}) atTop (𝓝 0) := by
  apply convergence_of_tolerance_bound μ
    (fun N t => {z | ∃ w, near z t w ∧ ε ≤ |(N:ℝ)*energy w-π|})
    _ s rate (energy_concentration μ sym h₂ σ hσ var ε hε)
  rintro N s t hst z ⟨w,hw,bad⟩
  exact ⟨w,near_mono hst hw,bad⟩

end GameUniqueness.NearOptimalStrategy
