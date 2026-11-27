import MatrixGames.EquilibriumCertificates.GaussianRiskTransfer
import MatrixGames.EquilibriumCertificates.FootprintExtraction
import MatrixGames.EquilibriumCertificates.ScreenedSampling

/-! # Rare-output probabilities under stopped Gaussian shifts

Opposite Gaussian shifts cancel the random score on every observed record.
The sum of their likelihoods is at least two minus the realized squared
shift budget. Integrating on the complement of an event gives a comparison
linear in its probability and in the expected stopping time.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RareEvents
open MeasureTheory ProbabilityTheory Real Set Function MatrixGames.EquilibriumCertificates
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ}

private def logWeight {I : Type*} (u : I→ℝ) (xs : List (I × ℝ)) :=
  (xs.map fun a => u a.1*a.2-(u a.1)^2/2).sum

private theorem weight_exp {I : Type*} [DecidableEq I] (u : I→ℝ) (xs : List (I × ℝ)) :
    recordLikelihood u xs = exp (logWeight u xs) := by
  induction xs with
  | nil => simp [logWeight,recordLikelihood]
  | cons hd xs ih =>
    rcases hd with ⟨i,y⟩
    simp [recordLikelihood,logWeight,exp_add,ih]

private theorem opposite (u : Cell n m→ℝ) (xs : List (Cell n m × ℝ)) {d : ℝ} (hd : ∀ i, (u i)^2≤d) :
    2 ≤ recordLikelihood u xs + recordLikelihood (fun i => -u i) xs + xs.length*d := by
  have cancel : -(xs.length*d) ≤ logWeight u xs+logWeight (fun i => -u i) xs := by
    induction xs with
    | nil => simp [logWeight]
    | cons h xs ih =>
      rcases h with ⟨i,y⟩
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      change _ ≤ (u i*y-(u i)^2/2+logWeight u xs)+(-u i*y-(-u i)^2/2+logWeight (fun i => -u i) xs)
      nlinarith only [ih,hd i]
  rw [weight_exp,weight_exp]
  linarith only [cancel,add_one_le_exp (logWeight u xs),add_one_le_exp (logWeight (fun i => -u i) xs)]

private def layer (P : Rule n m) (t : ℕ) (U : Set (Answer n m)) :=
  {ω : Tape n m | firstStop P t ω ∧ P.advice t (atStage P ω t)∈U}

private theorem measurable_first (P : Rule n m) (t : ℕ) : MeasurableSet {ω | firstStop P t ω} := by
  simpa only [Set.preimage,firstAtHistory_iff] using ((measurable_atStage P t) (firstAtHistory_measurable P t))

private theorem layer_m (P : Rule n m) (t : ℕ) {U : Set (Answer n m)} (hm : MeasurableSet U) :
    MeasurableSet (layer P t U) :=
  (measurable_first P t).inter (((P.advice_m t).comp (measurable_atStage P t)) hm)

private theorem disjoint_first (P : Rule n m) :
    Pairwise (Disjoint on fun t => {ω | firstStop P t ω}) := by
  intro t s h
  apply Set.disjoint_left.mpr
  intro ω ht hs
  rcases lt_or_gt_of_ne h with ts|st
  · exact hs.2 ⟨_,ts⟩ ht.1
  · exact ht.2 ⟨_,st⟩ hs.1

private theorem sum_layer (P : Rule n m) (μ : Measure (Tape n m)) {U : Set (Answer n m)}
    (hm : MeasurableSet U) : (∑' t, μ (layer P t U)) = μ (stoppedWith P fun x => x∈U) := by
  rw [←measure_iUnion (fun i j h => (disjoint_first P h).mono (fun _ x => x.1) (fun _ x => x.1))
    (fun t => layer_m P t hm)]
  congr 1; ext ω; simp [stoppedWith,layer]

private theorem time_charge (P : Rule n m) {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (E : CellLaws A c) :
    (∑' t : ℕ, (t:ℝ≥0∞)*law E {ω | firstStop P t ω}) ≤ expected P E := by
  have each (t : ℕ) : (t:ℝ≥0∞)*law E {ω | firstStop P t ω} =
      ∫⁻ ω in {ω | firstStop P t ω}, count P ω ∂law E := by
    rw [←setLIntegral_const]
    apply setLIntegral_congr_fun (measurable_first P t)
    exact ae_of_all _ (fun ω h => (count_eq_firstStop P ω h).symm)
  simp_rw [each]
  rw [←lintegral_iUnion (measurable_first P) (disjoint_first P)]
  exact setLIntegral_le_lintegral _ _

private theorem layer_change (P : Rule n m) (A : Fin n→Fin m→ℝ) (u : Cell n m→ℝ)
    (t : ℕ) {U : Set (Answer n m)} (hm : MeasurableSet U) :
    law (gaussianCells (shiftedBoard A id u)) (layer P t U) =
    ∫⁻ ω in layer P t U, ENNReal.ofReal (recordLikelihood u
      (gaussianRecord P A id t (atStage P ω t))) ∂law (gaussianCells A) := by
  classical
  let S := P.advice t ⁻¹' U
  let f := S.indicator (fun _ => (1:ℝ≥0∞))
  have change := gaussian_firstStop_change P A id u t f (measurable_const.indicator ((P.advice_m t) hm))
  have eq₁ (B : Fin n→Fin m→ℝ) : (∫⁻ ω in {ω | firstStop P t ω}, f (atStage P ω t) ∂law (gaussianCells B))
      = law (gaussianCells B) (layer P t U) := by
    change (∫⁻ ω in _, ((fun ω => atStage P ω t) ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞)) ω ∂_) = _
    rw [lintegral_indicator ((measurable_atStage P t) ((P.advice_m t) hm)),setLIntegral_one,
      Measure.restrict_apply ((measurable_atStage P t) ((P.advice_m t) hm))]
    congr 1; ext; simp [layer,S,and_comm]
  rw [eq₁] at change
  rw [change,←lintegral_indicator (layer_m P t hm),←lintegral_indicator (measurable_first P t)]
  apply lintegral_congr
  intro ω
  by_cases h : firstStop P t ω <;> by_cases a : P.advice t (atStage P ω t) ∈ U <;>
    simp [f,S,layer,h,a]

private theorem one_layer (P : Rule n m) (A : Fin n→Fin m→ℝ) (u : Cell n m→ℝ)
    {d : ℝ} (dd : 0≤d) (hd : ∀ i, (u i)^2≤d) (t : ℕ) {U : Set (Answer n m)} (hm : MeasurableSet U) :
    2*law (gaussianCells A) (layer P t U) ≤ law (gaussianCells (shiftedBoard A id u)) (layer P t U) +
      law (gaussianCells (shiftedBoard A id (fun i => -u i))) (layer P t U) +
      ENNReal.ofReal d*((t:ℝ≥0∞)*law (gaussianCells A) {ω | firstStop P t ω}) := by
  let μ := law (gaussianCells A)
  let X (v : Cell n m→ℝ) (ω) := ENNReal.ofReal (recordLikelihood v (gaussianRecord P A id t (atStage P ω t)))
  have xm v : Measurable (X v) := ENNReal.measurable_ofReal.comp
    ((record_joint P A id t).comp (measurable_const.prodMk (measurable_atStage P t)))
  rw [layer_change P A u t hm,layer_change P A _ t hm]
  have len (j : ℕ) (h : Past) : (gaussianRecord P A id j h).length = j := by
    induction j generalizing h <;> simp_all [gaussianRecord]
  have bound ω : (2:ℝ≥0∞) ≤ X u ω + X (fun i => -u i) ω + ENNReal.ofReal d*(t:ℝ≥0∞) := by
    let xs := gaussianRecord P A id t (atStage P ω t)
    have vpos v : 0≤recordLikelihood v xs := by rw [weight_exp]; positivity
    have b := ENNReal.ofReal_le_ofReal (opposite u xs hd)
    rw [ENNReal.ofReal_add (add_nonneg (vpos _) (vpos _)) (mul_nonneg (Nat.cast_nonneg _) dd),
      ENNReal.ofReal_add (vpos _) (vpos _),ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at b
    simpa only [X,xs,len,ENNReal.ofReal_ofNat,mul_comm] using b
  have h := lintegral_mono (μ:=μ.restrict (layer P t U)) bound
  rw [lintegral_add_right _ measurable_const,lintegral_add_left (xm u),lintegral_const,lintegral_const,
    Measure.restrict_apply_univ] at h
  apply h.trans
  apply add_le_add_left
  rw [mul_assoc]
  exact mul_le_mul_left' (mul_le_mul_left' (measure_mono (fun _ h => h.1)) _) _

/-- A Gaussian alternative can raise the probability of any measurable
returned event by at most the reference event probability and one expected
quadratic query budget. The cap is removed by summing disjoint first stops. -/
theorem shifted_event_le (P : Rule n m) (A : Fin n→Fin m→ℝ) (u : Cell n m→ℝ)
    {d : ℝ} (dd : 0≤d) (hd : ∀ i, (u i)^2≤d) {U : Set (Answer n m)} (hm : MeasurableSet U)
    (stopsA : ∀ᵐ ω ∂law (gaussianCells A), ∃ t, stops P t ω)
    {T : ℝ} (Tpos : 0≤T) (cost : expected P (gaussianCells A) ≤ ENNReal.ofReal T) :
    (law (gaussianCells (shiftedBoard A id u))).real (stoppedWith P fun x => x∈U) ≤
      2*(law (gaussianCells A)).real (stoppedWith P fun x => x∈U) + d*T := by
  let μ (v : Cell n m→ℝ) := law (gaussianCells (shiftedBoard A id v))
  let E := stoppedWith P (fun x => x∈U)
  let N := stoppedWith P (fun x => x∈Uᶜ)
  have b := ENNReal.tsum_le_tsum (fun t => one_layer P A u dd hd t hm.compl)
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_add,sum_layer P _ hm.compl] at b
  have c := (time_charge P (gaussianCells A)).trans cost
  have f : 2*law (gaussianCells A) N ≤ μ u N + μ (fun i => -u i) N + ENNReal.ofReal d*ENNReal.ofReal T :=
    b.trans (add_le_add_left (mul_le_mul_left' c _) _)
  have fin : μ u N + μ (fun i => -u i) N + ENNReal.ofReal d*ENNReal.ofReal T ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr; refine ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩,?_⟩
    finiteness
  have real := ENNReal.toReal_mono fin f
  rw [ENNReal.toReal_add (a:=(μ u) N+(μ (fun i => -u i)) N) (by finiteness) (by finiteness),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at real
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal dd,
    ENNReal.toReal_ofReal Tpos,←measureReal_def] at real
  have dis : Disjoint E N := Set.disjoint_left.mpr (by
    rintro ω ⟨t,ht,g⟩ ⟨s,hs,bad⟩
    rcases lt_trichotomy t s with h|h|h
    · exact hs.2 ⟨t,h⟩ ht.1
    · subst s; exact bad g
    · exact ht.2 ⟨s,h⟩ hs.1)
  have hn := measurable_stoppedWith P hm.compl
  have union (ν : Measure (Tape n m)) [IsProbabilityMeasure ν] :
      ν.real E+ν.real N ≤ 1 := (measureReal_union dis hn).symm.le.trans
        (by simpa using measureReal_mono (μ:=ν) (subset_univ (E∪N)))
  have all : ∀ᵐ ω ∂law (gaussianCells A), ω∈E∪N := by
    classical
    filter_upwards [stopsA] with ω ex
    let j := Nat.find ex
    have fst : firstStop P j ω := ⟨Nat.find_spec ex,fun i => Nat.find_min ex i.isLt⟩
    by_cases h : P.advice j (atStage P ω j)∈U
    · exact Or.inl ⟨j,fst,h⟩
    · exact Or.inr ⟨j,fst,h⟩
  have base : (law (gaussianCells A)).real E+(law (gaussianCells A)).real N=1 := by
    have ae : (E∪N : Set (Tape n m)) =ᵐ[law (gaussianCells A)] (univ : Set (Tape n m)) := ae_eq_univ.mpr all
    rw [←measureReal_union dis hn,measureReal_congr ae,measureReal_univ_eq_one]
  change (μ u).real E ≤ _
  change 2*(law (gaussianCells A)).real N ≤ (μ u).real N+(μ (fun i => -u i)).real N+d*T at real
  linarith only [base,real,union (μ u),union (μ (fun i => -u i)),
    measureReal_nonneg (μ:=μ (fun i => -u i)) (s:=E)]


private def energy {I : Type*} (u : I→ℝ) (xs : List (I×ℝ)) :=
  (xs.map fun z => (u z.1)^2).sum

private theorem energy_nonneg {I : Type*} (u : I→ℝ) (xs : List (I×ℝ)) : 0≤energy u xs := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih => exact add_nonneg (sq_nonneg _) ih

private theorem opposite_energy (u : Cell n m→ℝ) (xs : List (Cell n m×ℝ)) :
    2 ≤ recordLikelihood u xs+recordLikelihood (fun i => -u i) xs+energy u xs := by
  have cancel : logWeight u xs+logWeight (fun i => -u i) xs = -energy u xs := by
    induction xs with
    | nil => simp [logWeight,energy]
    | cons x xs ih =>
      change (_+logWeight u xs)+(_+logWeight (fun i => -u i) xs) = -(_+energy u xs)
      dsimp; nlinarith only [ih]
  rw [weight_exp,weight_exp]
  linarith only [cancel,add_one_le_exp (logWeight u xs),add_one_le_exp (logWeight (fun i => -u i) xs)]

private theorem energies {I : Type*} [Fintype I] (u : I→Cell n m→ℝ) (xs : List (Cell n m×ℝ))
    {d : ℝ} (dd : ∀ a, (∑ i, (u i a)^2) ≤ d) : (∑ i, energy (u i) xs)≤xs.length*d := by
  induction xs with
  | nil => simp [energy]
  | cons a xs ih =>
    simp only [energy,List.map_cons,List.sum_cons,Finset.sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one]
    change _+(∑ i,energy (u i) xs)≤_; linarith [dd a.1]

private theorem families_layer {I : Type*} [Fintype I] (P : Rule n m) (A : Fin n→Fin m→ℝ)
    (u : I→Cell n m→ℝ) {d : ℝ} (dd : 0≤d) (cap : ∀ a, (∑ i,(u i a)^2)≤d)
    (t : ℕ) (U : I→Set (Answer n m)) (hm : ∀ i, MeasurableSet (U i)) :
    (∑ i, 2*law (gaussianCells A) (layer P t (U i))) ≤
      (∑ i, law (gaussianCells (shiftedBoard A id (u i))) (layer P t (U i))) +
      (∑ i, law (gaussianCells (shiftedBoard A id (fun a => -u i a))) (layer P t (U i))) +
      ENNReal.ofReal d*((t:ℝ≥0∞)*law (gaussianCells A) {ω | firstStop P t ω}) := by
  classical
  let μ := law (gaussianCells A)
  let xs (ω : Tape n m) := gaussianRecord P A id t (atStage P ω t)
  let X (f : Cell n m→ℝ) (ω : Tape n m) := ENNReal.ofReal (recordLikelihood f (xs ω))
  have xm f : Measurable (X f) := ENNReal.measurable_ofReal.comp
    ((record_joint P A id t).comp (measurable_const.prodMk (measurable_atStage P t)))
  let L i := layer P t (U i)
  let S := {ω | firstStop P t ω}
  have ml i : MeasurableSet (L i) := layer_m P t (hm i)
  have ms : MeasurableSet S := measurable_first P t
  have len (j : ℕ) (h : Past) : (gaussianRecord P A id j h).length=j := by
    induction j generalizing h <;> simp_all [gaussianRecord]
  have calcX (f : Cell n m→ℝ) (i : I) :
      law (gaussianCells (shiftedBoard A id f)) (L i) = ∫⁻ ω, (L i).indicator (X f) ω ∂μ := by
    rw [lintegral_indicator (ml i)]; exact layer_change P A f t (hm i)
  change (∑ i,2*μ (L i)) ≤ (∑ i,law (gaussianCells (shiftedBoard A id (u i))) (L i))+
    (∑ i, law (gaussianCells (shiftedBoard A id (fun a => -u i a))) (L i))+ENNReal.ofReal d*((t:ℝ≥0∞)*μ S)
  simp_rw [calcX]
  have calc0 i : 2*μ (L i) = ∫⁻ ω, (L i).indicator (fun _ => (2:ℝ≥0∞)) ω ∂μ := by
    rw [lintegral_indicator (ml i),lintegral_const,Measure.restrict_apply_univ]
  change (∑ i,2*μ (L i))≤_
  simp_rw [calc0]
  have ct : ENNReal.ofReal d*((t:ℝ≥0∞)*μ S) = ∫⁻ ω, S.indicator (fun _ => ENNReal.ofReal d*(t:ℝ≥0∞)) ω ∂μ := by
    rw [lintegral_indicator ms,lintegral_const,Measure.restrict_apply_univ,mul_assoc]
  rw [ct,←lintegral_finset_sum _ (fun i _ => measurable_const.indicator (ml i)),
    ←lintegral_finset_sum _ (fun i _ => (xm (u i)).indicator (ml i)),
    ←lintegral_finset_sum _ (fun i _ => (xm (fun a => -u i a)).indicator (ml i)),
    ←lintegral_add_right _ (Finset.measurable_sum _
      (fun i _ => (xm (fun a => -u i a)).indicator (ml i))),←lintegral_add_right _ (measurable_const.indicator ms)]
  apply lintegral_mono; intro ω
  dsimp only
  by_cases fs : ω∈S
  · rw [Set.indicator_of_mem fs]
    have each (i : I) : (L i).indicator (fun _ => (2:ℝ≥0∞)) ω ≤
        (L i).indicator (X (u i)) ω + (L i).indicator (X (fun a => -u i a)) ω + ENNReal.ofReal (energy (u i) (xs ω)) := by
      by_cases yes : ω∈L i
      · simp only [Set.indicator_of_mem yes]
        have nn (f : Cell n m→ℝ) : 0≤recordLikelihood f (xs ω) := by rw [weight_exp]; positivity
        have en := energy_nonneg (u i) (xs ω)
        simpa only [X,ENNReal.ofReal_ofNat,ENNReal.ofReal_add (add_nonneg (nn _) (nn _)) en,
          ENNReal.ofReal_add (nn _) (nn _)] using ENNReal.ofReal_le_ofReal (opposite_energy (u i) (xs ω))
      · simp [Set.indicator_of_not_mem yes]
    have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
    simp only [Finset.sum_add_distrib] at bound
    apply bound.trans; apply add_le_add_left
    have en i := energy_nonneg (u i) (xs ω)
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => en _),←ENNReal.ofReal_natCast t,←ENNReal.ofReal_mul dd]
    exact ENNReal.ofReal_le_ofReal ((energies u (xs ω) cap).trans_eq (by dsimp only [xs]; rw [len]; ring))
  · have outside (i : I) : ω∉L i := fun h => fs h.1
    simp [Set.indicator_of_not_mem,outside,fs]


private theorem complement_probability (P : Rule n m) {A : Fin n→Fin m→ℝ} {c : ℝ≥0}
    (E : CellLaws A c) (st : ∀ᵐ ω ∂law E, ∃ t, stops P t ω) (U : Set (Answer n m)) (hm : MeasurableSet U) :
    (law E).real (stoppedWith P fun x => x∈Uᶜ)=1-(law E).real (stoppedWith P fun x => x∈U) := by
  let V := stoppedWith P (fun x => x∈U)
  let W := stoppedWith P (fun x => x∈Uᶜ)
  have dis : Disjoint V W := Set.disjoint_left.mpr (by
    rintro ω ⟨s,hs,ok⟩ ⟨t,ht,fail⟩
    rcases lt_trichotomy s t with h|h|h
    · exact ht.2 ⟨s,h⟩ hs.1
    · subst t; exact fail ok
    · exact hs.2 ⟨t,h⟩ ht.1)
  have full : ∀ᵐ ω ∂law E, ω∈V∪W := by
    classical
    filter_upwards [st] with ω h
    let j := Nat.find h
    have fs : firstStop P j ω := ⟨Nat.find_spec h,fun i => Nat.find_min h i.isLt⟩
    by_cases ok : P.advice j (atStage P ω j)∈U
    · exact Or.inl ⟨j,fs,ok⟩
    · exact Or.inr ⟨j,fs,ok⟩
  have all : (law E).real V+(law E).real W=1 := by
    have ae : (V∪W : Set (Tape n m)) =ᵐ[law E] (Set.univ : Set (Tape n m)) := ae_eq_univ.mpr full
    rw [←measureReal_union dis (measurable_stoppedWith P hm.compl),measureReal_congr ae,measureReal_univ_eq_one]
  change (law E).real W = 1-(law E).real V; linarith

/-- Alternatives acting on distinct rows share one quadratic query budget.
The result also applies to overlapping shifts with a uniform bound on the
sum of the squared shifts of each individual cell. -/
theorem shifted_event_family {I : Type*} [Fintype I] (P : Rule n m) (A : Fin n→Fin m→ℝ)
    (u : I→Cell n m→ℝ) {d : ℝ} (dd : 0≤d) (cap : ∀ a, (∑ i,(u i a)^2)≤d)
    (U : I→Set (Answer n m)) (hm : ∀ i, MeasurableSet (U i))
    (halt : ∀ B : Fin n→Fin m→ℝ, ∀ᵐ ω ∂law (gaussianCells B), ∃ t, stops P t ω)
    {T : ℝ} (tp : 0≤T) (cost : expected P (gaussianCells A)≤ENNReal.ofReal T) :
    (∑ i,(law (gaussianCells (shiftedBoard A id (u i)))).real (stoppedWith P fun x => x∈U i)) ≤
      2*(∑ i,(law (gaussianCells A)).real (stoppedWith P fun x => x∈U i))+d*T := by
  classical
  let plus i := shiftedBoard A id (u i)
  let minus i := shiftedBoard A id (fun a => -u i a)
  let μ (B : Fin n→Fin m→ℝ) := law (gaussianCells B)
  let E i := stoppedWith P (fun x => x∈U i)
  let N i := stoppedWith P (fun x => x∈(U i)ᶜ)
  have h := ENNReal.tsum_le_tsum (fun t => families_layer P A u dd cap t (fun i => (U i)ᶜ) (fun i => (hm i).compl))
  have swap (f : I→ℕ→ℝ≥0∞) : (∑' t, ∑ i, f i t) = ∑ i, ∑' t, f i t :=
    Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
  have sl (ν : Measure (Tape n m)) (i : I) := sum_layer P ν (hm i).compl
  simp only [ENNReal.tsum_add,swap,ENNReal.tsum_mul_left,sl] at h
  have ch := (time_charge P (gaussianCells A)).trans cost
  have bd : (∑ i,2*μ A (N i))≤ (∑ i,μ (plus i) (N i))+(∑ i,μ (minus i) (N i))+ENNReal.ofReal d*ENNReal.ofReal T :=
    h.trans (add_le_add_left (mul_le_mul_left' ch _) _)
  have fin (B : I→Fin n→Fin m→ℝ) : (∑ i, μ (B i) (N i))≠∞ := ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)
  have ne : (∑ i,μ (plus i) (N i))+(∑ i,μ (minus i) (N i))+ENNReal.ofReal d*ENNReal.ofReal T≠∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨fin plus,fin minus⟩,by finiteness⟩
  have rr := ENNReal.toReal_mono ne bd
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨fin plus,fin minus⟩) (by finiteness),ENNReal.toReal_add (fin plus) (fin minus),
    ENNReal.toReal_sum (fun _ _ => by finiteness),ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at rr
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal dd,ENNReal.toReal_ofReal tp,←measureReal_def] at rr
  have cp (B : Fin n→Fin m→ℝ) i : (μ B).real (N i) = 1-(μ B).real (E i) :=
    complement_probability P (gaussianCells B) (halt B) _ (hm i)
  simp only [cp,mul_sub,mul_one,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ←Finset.mul_sum] at rr
  change (∑ i,(μ (plus i)).real (E i))≤2*(∑ i,(μ A).real (E i))+d*T
  linarith only [rr,Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => (μ (minus i)).real (E i)) (fun _ _ => measureReal_nonneg)]


theorem stopped_measure_sum (P : Rule n m) (μ : Measure (Tape n m)) (U : Set (Answer n m))
    (h : MeasurableSet U) : μ (stoppedWith P fun x => x∈U) =
      ∑' t, μ {ω | firstStop P t ω ∧ P.advice t (atStage P ω t)∈U} := (sum_layer P μ h).symm

theorem stopping_strata_sum (P : Rule n m) (μ : Measure (Tape n m)) [IsProbabilityMeasure μ] :
    (∑' t, μ {ω | firstStop P t ω}) ≤ 1 := by
  rw [←measure_iUnion (disjoint_first P) (measurable_first P)]
  exact prob_le_one

theorem stopping_strata_cost (P : Rule n m) {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (E : CellLaws A c) :
    (∑' t : ℕ, (t:ℝ≥0∞)*law E {ω | firstStop P t ω})≤expected P E := time_charge P E

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RareEvents

