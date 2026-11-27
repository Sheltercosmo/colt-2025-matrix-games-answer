import MatrixGames.EquilibriumCertificates.SmallSlackGaussianShift
import MatrixGames.EquilibriumCertificates.StrategyEnergy

/-! # A Gaussian row above most competing rows

The rows may have unrelated means and unequal standard deviations. Ranking a
deterministic upper quantile isolates a small set of candidates for a high
row. Counting the other exceedances requires only their marginal tail bounds.
-/

open MeasureTheory ProbabilityTheory Set Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixGames.EquilibriumCertificates.RowSpacing
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The top `k` values in a finite collection, allowing ties. -/
theorem top_subset (I : Finset ι) (f : ι → ℝ) (k : ℕ) (hk : k ≤ I.card) :
    ∃ S ⊆ I, S.card = k ∧ ∀ i ∈ S, ∀ j ∈ I \ S, f j ≤ f i := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨S,sub,card,order⟩ := ih (by omega)
    obtain ⟨a,ha,largest⟩ := (I \ S).exists_max_image f
      (sdiff_nonempty_of_card_lt_card (by omega))
    obtain ⟨haI,haS⟩ := mem_sdiff.mp ha
    refine ⟨insert a S,insert_subset haI sub,by simp [haS,card],?_⟩
    intro i hi j hj
    have hjI := (mem_sdiff.mp hj).1
    have hjS : j ∉ S := fun h => (mem_sdiff.mp hj).2 (mem_insert_of_mem h)
    have hj' := mem_sdiff.mpr ⟨hjI,hjS⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact largest j hj'
    · exact order i hi j hj'

/-- An observed row beats all but a stated number of retained rows by a given margin. -/
def Separated (I : Finset ι) (r : ℕ) (g : ℝ) (y : ι → ℝ) : Prop :=
  ∃ i ∈ I, ∃ J : Finset ι, J.card ≤ r ∧ ∀ j ∈ I \ J, y j + g ≤ y i

theorem measurableSet_separated (I : Finset ι) (r : ℕ) (g : ℝ) :
    MeasurableSet {y : ι → ℝ | Separated I r g y} := by
  unfold Separated
  simp only [setOf_exists, setOf_and, setOf_forall]
  exact .iUnion fun i => (MeasurableSet.const _).inter (.iUnion fun J =>
    (MeasurableSet.const _).inter (.iInter fun j => .iInter fun _ =>
      measurableSet_le ((measurable_pi_apply j).add_const _) (measurable_pi_apply i)))

omit [Fintype ι] in
/-- The deterministic implication underlying the two tail estimates. -/
theorem separated_of_exceedances (I S : Finset ι) (m s u : ι → ℝ) (z a v : ℝ)
    (sub : S ⊆ I) (ha : 0 ≤ a) (hs : ∀ j ∈ I, v ≤ s j) (hn : ∀ j ∈ I, 0 ≤ s j)
    (hi : ∀ i ∈ S, z ≤ m i+s i*a) (lo : ∀ j ∈ I \ S, m j+s j*a ≤ z)
    (hit : ∃ i ∈ S, 2*a < u i) :
    Separated I (S.card + ((I \ S).filter (fun j => a < u j)).card) (v*a)
      (fun i => m i+s i*u i) := by
  obtain ⟨i,his,hu⟩ := hit
  let J := (I \ S).filter (fun j => a < u j)
  refine ⟨i,sub his,S ∪ J,card_union_le _ _,?_⟩
  intro j hj
  obtain ⟨hjI,hjout⟩ := mem_sdiff.mp hj
  have hjS : j ∉ S := fun h => hjout (mem_union_left _ h)
  have hju : u j ≤ a := le_of_not_gt fun h => hjout (mem_union_right _ (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hjI,hjS⟩,h⟩))
  have left := mul_le_mul_of_nonneg_left hju (hn j hjI)
  have right := mul_le_mul_of_nonneg_left hu.le (hn i (sub his))
  have gap := mul_le_mul_of_nonneg_right (hs i (sub his)) ha
  dsimp only
  nlinarith [hi i his,lo j (mem_sdiff.mpr ⟨hjI,hjS⟩)]

/-- A diffuse strategy loses half the margin when the exceptional rows carry at most half its mass. -/
theorem diffuse_regret (I : Finset ι) (r : ℕ) {g : ℝ} (hg : 0 ≤ g)
    (y p : ι → ℝ) (mass : ∑ i,p i=1) (pos : ∀ i,0≤p i)
    (energy : (((Finset.univ \ I).card+r:ℕ):ℝ) * (∑ i,(p i)^2) ≤ 1/4)
    (sep : Separated I r g y) :
    ∃ b, g/2 ≤ y b-∑ i,p i*y i := by
  classical
  obtain ⟨i,hi,J,hJ,order⟩ := sep
  obtain ⟨b,_,best⟩ := univ.exists_max_image y ⟨i,mem_univ _⟩
  let E := (Finset.univ \ I) ∪ J
  have card : E.card ≤ (Finset.univ \ I).card+r := (Finset.card_union_le _ _).trans (Nat.add_le_add_left hJ _)
  have cs := sum_mul_sq_le_sq_mul_sq E p (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,Nat.cast_ofNat] at cs
  have sq : (∑ j ∈ E, (p j)^2) ≤ ∑ j,(p j)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => sq_nonneg _)
  have prod := mul_le_mul (show (E.card:ℝ) ≤ (((Finset.univ \ I).card+r:ℕ):ℝ) by exact_mod_cast card) sq
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hmass : ∑ j ∈ E, p j ≤ 1/2 := by nlinarith
  have debt (j : ι) : (if j∈E then 0 else p j*g) ≤ p j*(y b-y j) := by
    by_cases h : j∈E
    · simp only [if_pos h]
      exact mul_nonneg (pos j) (sub_nonneg.mpr (best j (mem_univ j)))
    · simp only [if_neg h]
      apply mul_le_mul_of_nonneg_left _ (pos j)
      have hjI : j ∈ I := by
        by_contra hn
        apply h
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
      have hjJ : j ∉ J := fun hj => h (mem_union_right _ hj)
      linarith [order j (mem_sdiff.mpr ⟨hjI,hjJ⟩),best i (mem_univ _)]
  have h := sum_le_sum (s:=univ) fun j _ => debt j
  have splitmass := sum_sdiff (subset_univ E) (f:=p)
  simp only [sum_ite, sum_const_zero, zero_add, mul_sub, sum_sub_distrib, ←sum_mul,
    mass, one_mul] at h
  have es : univ.filter (fun a => a ∉ E) = Finset.univ \ E := by ext; simp
  rw [es] at h
  exact ⟨b,le_trans (by nlinarith [mul_nonneg hg (show 0 ≤ (∑ j ∈ Finset.univ \ E,p j)-1/2 by linarith)]) h⟩


private theorem cylinder (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Finset ι) (B : Set ℝ) :
    (Measure.pi fun _ : ι => ν).real {u | ∀ i ∈ S, u i ∈ B} = (ν.real B)^S.card := by
  have eq : {u : ι → ℝ | ∀ i ∈ S, u i ∈ B} =
      Set.univ.pi (fun i => if i∈S then B else Set.univ) := by
    ext u
    simp only [mem_setOf_eq,Set.mem_pi,Set.mem_univ,forall_true_left]
    constructor
    · intro h i
      split <;> rename_i hi
      · exact h i hi
      · trivial
    · intro h i hi
      simpa [hi] using h i
  simp [measureReal_def,eq,Measure.pi_pi,apply_ite,Finset.prod_ite]

private theorem excess_count (ν : Measure ℝ) [IsProbabilityMeasure ν] (L : Finset ι)
    (a : ℝ) (b : ℕ) (hb : 0<b) :
    (Measure.pi fun _ : ι => ν).real {u | b < (L.filter (fun j => a < u j)).card} ≤
      L.card*ν.real (Ioi a)/b := by
  classical
  let μ := Measure.pi fun _ : ι => ν
  let E := fun i : ι => {u : ι → ℝ | a<u i}
  have sm (i) : MeasurableSet (E i) := measurableSet_lt measurable_const (measurable_pi_apply i)
  let f := fun i : ι => (E i).indicator (fun _ : ι → ℝ => (1:ℝ))
  have fi i : Integrable (f i) μ := (integrable_const 1).indicator (sm i)
  have val u : ∑ i ∈ L, f i u = ((L.filter (fun j => a < u j)).card:ℝ) := by
    simp [f,E,Set.indicator,Finset.sum_ite]
  have mark := mul_meas_ge_le_integral_of_nonneg (μ:=μ)
    (f:=fun u => ∑ i ∈ L,f i u) (ae_of_all _ fun u => by change (0:ℝ)≤∑ i ∈ L,f i u; rw [val]; positivity)
    (integrable_finset_sum _ fun i _ => fi i) (b:ℝ)
  have marginal i : μ.real (E i) = ν.real (Ioi a) := by
    simpa [E,μ] using cylinder ν ({i}:Finset ι) (Ioi a)
  have inte i : ∫ u, f i u ∂μ = ν.real (Ioi a) :=
    (integral_indicator_one (sm i)).trans (marginal i)
  simp only [integral_finset_sum L (fun i _ => fi i), inte, sum_const,nsmul_eq_mul] at mark
  have sub : {u : ι → ℝ | b < (L.filter (fun j => a < u j)).card} ⊆
      {u | (b:ℝ) ≤ ∑ i ∈ L,f i u} := by
    intro u hu
    change (b:ℝ) ≤ ∑ i ∈ L,f i u
    rw [val]
    exact_mod_cast Nat.le_of_lt hu
  have bb : (0:ℝ)<b := by exact_mod_cast hb
  apply (le_div_iff₀ bb).mpr
  calc
    _ ≤ μ.real {u | (b:ℝ) ≤ ∑ i ∈ L,f i u} * b :=
      mul_le_mul_of_nonneg_right (measureReal_mono sub (measure_ne_top _ _)) bb.le
    _ ≤ _ := by simpa [mul_comm] using mark

/-- Independent coordinates with a common standardized law. Only one tail
probability and one power of a distribution function enter the bound. -/
theorem spacing_failure (ν : Measure ℝ) [IsProbabilityMeasure ν] (I : Finset ι)
    (m s : ι → ℝ) (a v : ℝ) (ha : 0≤a) (hv : 0≤v) (hs : ∀ i∈I,v≤s i)
    (k b : ℕ) (hk : 0<k) (hI : k≤I.card) (hb : 0<b) :
    (Measure.pi fun _ : ι => ν).real
      {u | ¬Separated I (k+b) (v*a) (fun i => m i+s i*u i)} ≤
      (ν.real (Iic (2*a)))^k + (I.card:ℝ)*ν.real (Ioi a)/b := by
  classical
  let μ := Measure.pi fun _ : ι => ν
  obtain ⟨S,sub,card,rank⟩ := top_subset I (fun i => m i+s i*a) k hI
  obtain ⟨d,hd,lowest⟩ := S.exists_min_image (fun i => m i+s i*a)
    (card_pos.mp (card.symm ▸ hk))
  let hit := {u : ι→ℝ | ∀ i∈S,u i ∈ Iic (2*a)}
  let many := {u : ι→ℝ | b<((I \ S).filter (fun j => a < u j)).card}
  have subset : {u : ι→ℝ | ¬Separated I (k+b) (v*a) (fun i => m i+s i*u i)} ⊆ hit ∪ many := by
    intro u bad
    by_contra h
    have nh : u ∉ hit := fun hu => h (.inl hu)
    have nm : u ∉ many := fun hu => h (.inr hu)
    have existsHit : ∃ i∈S, 2*a < u i := by
      by_contra! h'
      exact nh h'
    obtain ⟨i,hi,J,bound,sep⟩ := separated_of_exceedances I S m s u (m d+s d*a) a v
      sub ha hs (fun j hj => hv.trans (hs j hj)) lowest (rank d hd) existsHit
    apply bad
    exact ⟨i,hi,J,bound.trans (Nat.add_le_add card.le (Nat.le_of_not_gt nm)),sep⟩
  have margin := excess_count ν (I \ S) a b hb
  have cardle : (((I \ S).card):ℝ) ≤ I.card := by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : I \ S ⊆ I)
  calc
    _ ≤ μ.real hit+μ.real many := (measureReal_mono subset (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    _ ≤ _ := by
      rw [show μ.real hit=(ν.real (Iic (2*a)))^k by rw [←card]; exact cylinder ν S _]
      exact add_le_add_left (margin.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cardle
        measureReal_nonneg) (by positivity))) _


private abbrev normal := gaussianReal 0 1

private theorem density_lower_unit (t x : ℝ) (ht : 0≤t) (hx : x ∈ Set.Ioc t (t+1)) :
    (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(t+1)^2/2) ≤ gaussianPDFReal 0 1 x := by
  change t<x ∧ x≤t+1 at hx
  dsimp [gaussianPDFReal]
  norm_num only [NNReal.coe_one,mul_one,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith only [sq_le_sq' (by linarith [hx.1] : -(t+1) ≤ x) hx.2]

private theorem real_normal_integral (B : Set ℝ) :
    normal.real B = ∫ x in B, gaussianPDFReal 0 1 x := by
  rw [measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

private theorem unit_interval_integral (t c : ℝ) : (∫ _ in Set.Ioc t (t+1),c) = c := by
  simp [Real.volume_real_Ioc]

/-- An elementary one-sided lower bound obtained by integrating a unit interval. -/
theorem normal_tail_lower {t : ℝ} (ht : 0≤t) :
    (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(t+1)^2/2) ≤ normal.real (Ioi t) := by
  let B : Set ℝ := Set.Ioc t (t+1)
  let c := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(t+1)^2/2)
  have hu : volume B < ⊤ := by simp [B]
  have hc : IntegrableOn (fun _ :ℝ => c) B volume := integrableOn_const.mpr (Or.inr hu)
  have hf : IntegrableOn (gaussianPDFReal 0 1) B volume := (integrable_gaussianPDFReal 0 1).integrableOn
  have bound := setIntegral_mono_on hc hf (show MeasurableSet B from measurableSet_Ioc)
    (fun x hx => density_lower_unit t x ht hx)
  rw [show (∫ _ in B,c) = c from unit_interval_integral t c, ← real_normal_integral B] at bound
  exact bound.trans (measureReal_mono (μ:=normal) (show B ⊆ Set.Ioi t from fun _ hx => hx.1) (measure_ne_top _ _))

/-- The standardized margin used for a board with `n` rows. -/
def scale (n : ℕ) := Real.sqrt (Real.log n)/8

private theorem normal_complement (a : ℝ) : normal.real (Iic a) = 1-normal.real (Ioi a) := by
  simpa using (measureReal_compl (μ:=normal) (s:=Ioi a) measurableSet_Ioi)

private def densityFactor := (Real.sqrt (2*Real.pi))⁻¹

private theorem normal_long_tail {n : ℕ} (hl : 16≤Real.log n) (hn : 0<n) :
    densityFactor/Real.sqrt n ≤ normal.real (Ioi (2*scale n)) := by
  have hroot : 4 ≤ Real.sqrt (Real.log n) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  have ha : 0≤scale n := by unfold scale; positivity
  have bound := normal_tail_lower (t:=2*scale n) (by positivity)
  have sqr := Real.sq_sqrt (show 0≤Real.log n by linarith)
  have small : (2*scale n+1)^2 ≤ Real.log n := by
    unfold scale
    nlinarith [sq_nonneg (Real.sqrt (Real.log n)-4)]
  have expBound := Real.exp_le_exp.mpr (show -(Real.log n/2) ≤ -(2*scale n+1)^2/2 by linarith)
  rw [Real.exp_neg,Real.exp_half,Real.exp_log (by exact_mod_cast hn : (0:ℝ)<n)] at expBound
  exact (mul_le_mul_of_nonneg_left expBound (show 0≤densityFactor by dsimp [densityFactor]; positivity) : _).trans
    (by simpa [densityFactor,div_eq_mul_inv] using bound)

private theorem sqrt_grows {κ : Type*} {l : Filter κ} {F : κ→ℝ}
    (h : Filter.Tendsto F l Filter.atTop) : Filter.Tendsto (fun k => Real.sqrt (F k)) l Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [h.eventually_ge_atTop ((max b 0)^2)] with k hk
  apply (le_max_left b 0).trans
  exact (Real.le_sqrt (le_max_right _ _) ((sq_nonneg _).trans hk)).mpr hk

/-- A uniform exceptional probability for every choice of row means and variances. -/
def failureBound (n : ℕ) := Real.exp (-(densityFactor * Real.sqrt n / 512)) +
  512*normal.real (Ioi (scale n))

theorem failureBound_tendsto : Filter.Tendsto failureBound Filter.atTop (nhds 0) := by
  have grow : Filter.Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) Filter.atTop Filter.atTop :=
    sqrt_grows tendsto_natCast_atTop_atTop
  have cg : 0<densityFactor/512 := by dsimp [densityFactor]; positivity
  have e := Real.tendsto_exp_neg_atTop_nhds_zero.comp (grow.const_mul_atTop cg)
  have scaleGrow : Filter.Tendsto scale Filter.atTop Filter.atTop :=
    (sqrt_grows (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const (by norm_num)
  have cdf := (ENNReal.continuousAt_toReal (measure_ne_top normal Set.univ)).tendsto.comp
    ((tendsto_measure_Iic_atTop normal).comp scaleGrow)
  have tails : Filter.Tendsto (fun n => normal.real (Ioi (scale n))) Filter.atTop (nhds 0) := by
    have eq (n : ℕ) : normal.real (Ioi (scale n)) = 1-normal.real (Iic (scale n)) := by
      simpa using (measureReal_compl (μ:=normal) (s:=Iic (scale n)) measurableSet_Iic)
    simp_rw [eq]
    simpa [Function.comp_def,measureReal_def] using (tendsto_const_nhds (x:=(1:ℝ))).sub cdf
  unfold failureBound
  simpa [Function.comp_def,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
    e.add (tails.const_mul 512)

/-- Uniform beyond a deterministic dimension, with a retained witness among the top rows. -/
theorem normal_spacing_eventually : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (I : Finset (Fin n)) (m s : Fin n → ℝ) (v : ℝ), 0≤v → (∀ i∈I,v≤s i) → n/256≤I.card →
    (Measure.pi fun _ : Fin n => normal).real
      {u | ¬Separated I (n/256 + n/256) (v*scale n) (fun i => m i+s i*u i)} ≤ failureBound n := by
  have lg := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 16
  filter_upwards [lg,Filter.eventually_ge_atTop 512] with n hlog large
  intro I m s v hv hs hI
  have hn : 0<n := by omega
  have kpos : 0<n/256 := by omega
  have large' : (n:ℝ) ≤ 512*(n/256:ℕ) := by exact_mod_cast (show n ≤ 512*(n/256) by omega)
  have root := Real.sqrt_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn)
  have cpos : 0≤densityFactor := by dsimp [densityFactor]; positivity
  have tail := normal_long_tail hlog hn
  have ha : 0≤scale n := by unfold scale; positivity
  have estimate := spacing_failure normal I m s (scale n) v ha hv hs _ _ kpos hI kpos
  apply estimate.trans (add_le_add _ _)
  · let t := normal.real (Ioi (2*scale n))
    have p : normal.real (Iic (2*scale n)) ≤ Real.exp (-t) := by
      rw [normal_complement]
      linarith [Real.add_one_le_exp (-t)]
    have pow := pow_le_pow_left₀ measureReal_nonneg p (n/256)
    rw [← Real.exp_nat_mul] at pow
    refine pow.trans (Real.exp_le_exp.mpr ?_)
    have low : densityFactor*Real.sqrt n ≤ 512*(n/256:ℕ)*t := by
      have prod := mul_le_mul_of_nonneg_right large' (show 0≤t from measureReal_nonneg)
      have more := (div_le_iff₀ root).mp tail
      have times := mul_le_mul_of_nonneg_right more root.le
      have hsq := Real.sq_sqrt (show (0:ℝ)≤n by positivity)
      calc
        _ ≤ t*(Real.sqrt n*Real.sqrt n) := by dsimp only [t]; linarith only [show densityFactor*Real.sqrt n ≤ (normal.real (Ioi (2*scale n))*Real.sqrt n)*Real.sqrt n from times]
        _ = (n:ℝ)*t := by rw [←sq,hsq,mul_comm]
        _ ≤ _ := prod
    linarith
  · apply (div_le_iff₀ (show (0:ℝ)<(n/256:ℕ) by exact_mod_cast kpos)).mpr
    have ci : (I.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin n)
    nlinarith [mul_le_mul_of_nonneg_right (ci.trans large') (measureReal_nonneg (μ:=normal) (s:=Ioi (scale n)))]


/-- The bound in the native product of Gaussian row-payoff laws. It also
allows zero variance outside the retained set. -/
theorem gaussian_spacing_eventually : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (I : Finset (Fin n)) (m : Fin n→ℝ) (V : Fin n→ℝ≥0) (v : ℝ),
      0≤v → (∀ i∈I,v≤Real.sqrt (V i)) → n/256≤I.card →
      (Measure.pi fun i => gaussianReal (m i) (V i)).real
        {y | ¬Separated I (n/256 + n/256) (v*scale n) y} ≤ failureBound n := by
  filter_upwards [normal_spacing_eventually] with n bound
  intro I m V v hv hs hI
  let s := fun i => Real.sqrt (V i)
  have mp i : MeasurePreserving (fun z : ℝ => m i+s i*z) normal (gaussianReal (m i) (V i)) := by
    have scaleMP : MeasurePreserving (s i * ·) normal (gaussianReal 0 (V i)) := by
      refine ⟨by fun_prop,?_⟩
      rw [gaussianReal_map_const_mul,mul_zero,mul_one]
      congr 1
      exact NNReal.eq (Real.sq_sqrt (V i).coe_nonneg)
    have shiftMP : MeasurePreserving (fun z : ℝ => z+m i) (gaussianReal 0 (V i)) (gaussianReal (m i) (V i)) :=
      ⟨by fun_prop,by simpa using gaussianReal_map_add_const (μ:=0) (v:=V i) (m i)⟩
    simpa [Function.comp_def,add_comm] using shiftMP.comp scaleMP
  let B := {y | ¬Separated I (n/256+n/256) (v*scale n) y}
  have hB : MeasurableSet B := (measurableSet_separated I _ _).compl
  have eq := (measurePreserving_pi _ _ mp).measure_preimage hB.nullMeasurableSet
  exact (congrArg ENNReal.toReal eq.symm).le.trans (bound I m s v hv hs hI)

end
end MatrixGames.EquilibriumCertificates.RowSpacing
