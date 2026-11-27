import MatrixGames.EquilibriumCertificates.ShiftedReportRisk
import MatrixGames.EquilibriumCertificates.AdaptiveGaussianLikelihood

/-! # Averaged likelihood cost of a row-and-column shift -/

open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators ENNReal NNReal
open MatrixGames.EquilibriumCertificates

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
noncomputable section
variable {n m : ℕ}

abbrev normalShifts (n m : ℕ) : Measure (Shift n m) :=
  Measure.pi (fun _ : Fin n ⊕ Fin m => gaussianReal 0 1)

def cellShift (a : ℝ) (z : Shift n m) (k : Cell n m) := a*(z (.inl k.1) + z (.inr k.2))

private theorem cell_moments (a : ℝ) (k : Cell n m) :
    Integrable (fun z => cellShift a z k) (normalShifts n m) ∧
    Integrable (fun z => (cellShift a z k)^2) (normalShifts n m) ∧
    (∫ z, cellShift a z k ∂normalShifts n m) = 0 ∧
    (∫ z, (cellShift a z k)^2 ∂normalShifts n m) = 2*a^2 := by
  let b := Real.sqrt 2
  have bp : 0 < b := Real.sqrt_pos.2 (by norm_num)
  have bs : b^2 = 2 := Real.sq_sqrt (by norm_num)
  let v : Fin n ⊕ Fin m → ℝ := Sum.elim
    (fun i => if i=k.1 then 1/b else 0) (fun j => if j=k.2 then 1/b else 0)
  have hv : ∑ i, (v i)^2=1 := by
    rw [Fintype.sum_sum_type]; simp [v,ite_pow,div_pow,bs]
    norm_num
  let f := fun z : Shift n m => ∑ i, v i*z i
  have hm : Measurable f := by dsimp [f]; fun_prop
  have mp : MeasurePreserving f (normalShifts n m) (gaussianReal 0 1) :=
    ⟨hm, gaussian_unit_projection v hv⟩
  have e (z : Shift n m) : cellShift a z k = (a*b) * f z := by
    dsimp [f, cellShift]; rw [Fintype.sum_sum_type]
    simp [v,ite_mul]; field_simp; ring
  have p2 := GaussianBridge.gaussian_second
  have p1 := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 p2.1
  have i1 := (mp.integrable_comp (g:=id) measurable_id.aestronglyMeasurable).2 (p1.integrable one_le_two)
  have i2 := (mp.integrable_comp (g:=fun x : ℝ => x^2) (by fun_prop)).2 p2.1
  have m1 : (∫ z, f z ∂normalShifts n m) = 0 := by
    have hh : (∫ z:ℝ, z ∂gaussianReal 0 1) = 0 :=
      (gaussianCells (n:=1) (m:=1) (fun _ _ => 0)).mean (0,0)
    change (∫ z, id z ∂gaussianReal 0 1) = 0 at hh
    rwa [← mp.map_eq, integral_map hm.aemeasurable measurable_id.aestronglyMeasurable] at hh
  have m2 : (∫ z, (f z)^2 ∂normalShifts n m) = 1 := by
    have hh := p2.2
    rwa [← mp.map_eq, integral_map hm.aemeasurable (by fun_prop)] at hh
  simp_rw [e,mul_pow]
  refine ⟨i1.const_mul _,i2.const_mul _,?_,?_⟩
  · rw [integral_const_mul,m1,mul_zero]
  · rw [integral_const_mul,m2,mul_one,bs]; ring

private theorem likelihood_pos (θ : Cell n m → ℝ) (xs : List (Cell n m × ℝ)) :
    0 < recordLikelihood θ xs := by
  induction xs with
  | nil => simp [recordLikelihood]
  | cons k xs ih => exact mul_pos (exp_pos _) ih

theorem record_log_likelihood_mean (a : ℝ) (xs : List (Cell n m × ℝ)) :
    Integrable (fun z => log (recordLikelihood (cellShift a z) xs)) (normalShifts n m) ∧
    (∫ z, log (recordLikelihood (cellShift a z) xs) ∂normalShifts n m) = - (xs.length:ℝ)*a^2 := by
  induction xs with
  | nil => simp [recordLikelihood]
  | cons k xs ih =>
    obtain ⟨c,y⟩ := k
    obtain ⟨hi,hs,hm,hq⟩ := cell_moments a c
    simp only [recordLikelihood, log_mul (exp_ne_zero _) (likelihood_pos _ _).ne', log_exp]
    have ti : Integrable (fun z => cellShift a z c*y - (cellShift a z c)^2/2) (normalShifts n m) :=
      (hi.mul_const y).sub (hs.div_const 2)
    refine ⟨ti.add ih.1,?_⟩
    rw [integral_add ti ih.1, integral_sub (hi.mul_const y) (hs.div_const 2),
      integral_mul_const, integral_div, hm, hq, ih.2, List.length_cons, Nat.cast_add_one]
    ring

private theorem bounded_record (a : ℝ) (xs : List (Cell n m × ℝ)) :
    Measurable (fun z => recordLikelihood (cellShift a z) xs) ∧
    ∃ M : ℝ, ∀ z, recordLikelihood (cellShift a z) xs ≤ M := by
  induction xs with
  | nil => exact ⟨measurable_const,1,fun _ => le_rfl⟩
  | cons k xs ih =>
    obtain ⟨i,y⟩ := k
    obtain ⟨mx,M,hM⟩ := ih
    refine ⟨?_, exp (y^2/2)*M, fun z => ?_⟩
    · simp only [recordLikelihood]
      exact (by unfold cellShift; fun_prop : Measurable (fun z : Shift n m =>
        exp (cellShift a z i*y-(cellShift a z i)^2/2))).mul mx
    · exact mul_le_mul (exp_le_exp.mpr (by nlinarith [sq_nonneg (cellShift a z i-y)]))
        (hM z) (likelihood_pos _ _).le (exp_pos _).le

/-- A finite posterior comparison before integrating over the reference record.
The coefficient of the alternative error can be tuned for every confidence. -/
theorem record_event_comparison (a : ℝ) (xs : List (Cell n m × ℝ)) (U : Set (Shift n m))
    (mU : MeasurableSet U) {rate : ℝ} (hrate : 0≤rate) :
    ENNReal.ofReal rate * normalShifts n m U + 1 ≤
      (∫⁻ z, ENNReal.ofReal (recordLikelihood (cellShift a z) xs) *
        (1 + ENNReal.ofReal (exp rate-1) * U.indicator (fun _ => (1:ℝ≥0∞)) z) ∂normalShifts n m) +
      ENNReal.ofReal ((xs.length:ℝ)*a^2) := by
  classical
  let ν := normalShifts n m
  let r := fun z => recordLikelihood (cellShift a z) xs
  let f := U.indicator (fun _ => (1:ℝ))
  have hf : Integrable f ν := (integrable_const 1).indicator mU
  obtain ⟨hm,M,hM⟩ := bounded_record a xs
  have hr (z) : 0<r z := likelihood_pos _ _
  have hM0 : 0 ≤ M := (hr (fun _ => 0)).le.trans (hM _)
  have ir : Integrable r ν := Integrable.mono' (integrable_const M) hm.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa [Real.norm_eq_abs, abs_of_pos (hr z),r] using hM z)
  obtain ⟨il,el⟩ := record_log_likelihood_mean a xs
  let c := exp rate - 1
  have hc : 0≤c := sub_nonneg.mpr (one_le_exp hrate)
  let b := fun z => r z + c * U.indicator r z
  have ib : Integrable b ν := ir.add ((ir.indicator mU).const_mul c)
  have hb z : 0≤b z := add_nonneg (hr z).le (mul_nonneg hc (indicator_nonneg (fun z _ => (hr z).le) _))
  have hi (z) : rate*f z + 1 + log (r z) ≤ b z := by
    by_cases hz : z ∈ U
    · simp only [b,f,indicator_of_mem hz,mul_one]
      have d := add_one_le_exp (rate + log (r z))
      rw [exp_add, exp_log (hr z)] at d
      dsimp [c]; linarith
    · simp only [b,f,indicator_of_not_mem hz,mul_zero,zero_add,add_zero]
      simpa [add_comm, exp_log (hr z)] using add_one_le_exp (log (r z))
  have hh := integral_mono (((hf.const_mul rate).add (integrable_const 1)).add il) ib hi
  have ee : (∫z, f z ∂ν) = ν.real U := by
    rw [show f = U.indicator (fun _ => (1:ℝ)) from rfl, integral_indicator mU]
    simp
  have zz : (∫ z, rate*f z+1+log (r z) ∂ν) = rate * ν.real U + 1 - xs.length*a^2 := by
    rw [integral_add (f:=fun z => rate*f z + 1) (g:=fun z => log (r z))
      ((hf.const_mul _).add (integrable_const _)) il,
      integral_add (f:=fun z => rate*f z) (g:=fun _ => (1:ℝ)) (hf.const_mul _) (integrable_const _),
      integral_const_mul,ee,integral_const,measureReal_univ_eq_one,one_smul,el]
    ring
  have hh' : rate * ν.real U + 1 ≤ (∫ z, b z ∂ν) + xs.length * a^2 := by
    change (∫ z, rate*f z + 1 + log (r z) ∂ν) ≤ ∫ z, b z ∂ν at hh
    rw [zz] at hh; linarith
  have he := ENNReal.ofReal_le_ofReal hh'
  rw [ENNReal.ofReal_add (mul_nonneg hrate measureReal_nonneg) zero_le_one,
    ENNReal.ofReal_mul hrate, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_one, ENNReal.ofReal_add (integral_nonneg hb) (by positivity),
    ofReal_integral_eq_lintegral_ofReal ib (ae_of_all _ hb)] at he
  refine he.trans_eq (congrArg (· + _) (lintegral_congr fun z => ?_))
  change ENNReal.ofReal (b z) = ENNReal.ofReal (r z) * _
  by_cases hz : z ∈ U
  · simp only [b,indicator_of_mem hz,mul_one]
    rw [show r z + c*r z = r z*(1+c) by ring, ENNReal.ofReal_mul (hr z).le,
      ENNReal.ofReal_add zero_le_one hc, ENNReal.ofReal_one]
  · simp [b,indicator_of_not_mem hz]

private theorem record_length (P : Rule n m) (A : Fin n → Fin m → ℝ) (t : ℕ) (x : Past) :
    (gaussianRecord P A id t x).length = t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ (ih _)

/-- A finite-horizon test evaluated on the original adaptive histories.
All probabilities on the right use the changed Gaussian observation law. -/
theorem adaptive_shift_risk (P : Rule n m) (A : Fin n → Fin m → ℝ) (a : ℝ) (t : ℕ)
    (U : Set (Shift n m × Past)) (mU : MeasurableSet U) {d : ℝ≥0∞}
    (hd : ∀ z, law (gaussianCells (rowColShift A a z)) {ω | (z,atStage P ω t) ∈ U} ≤ d)
    {rate : ℝ} (hrate : 0≤rate) :
    ENNReal.ofReal rate *
      (∫⁻ ω, normalShifts n m {z | (z,atStage P ω t) ∈ U} ∂law (gaussianCells A)) ≤
      ENNReal.ofReal (exp rate-1)*d + ENNReal.ofReal ((t:ℝ)*a^2) := by
  classical
  let ν := normalShifts n m
  let μ := law (gaussianCells A)
  let k := ENNReal.ofReal rate
  let j := ENNReal.ofReal (exp rate-1)
  let v := ENNReal.ofReal ((t:ℝ)*a^2)
  let g := fun w : Shift n m × Tape n m => (w.1, atStage P w.2 t)
  have mg : Measurable g := measurable_fst.prodMk ((measurable_atStage P t).comp measurable_snd)
  let V := g ⁻¹' U
  have mV : MeasurableSet V := mg mU
  let W := fun w : Shift n m × Tape n m => ENNReal.ofReal
    (recordLikelihood (cellShift a w.1) (gaussianRecord P A id t (atStage P w.2 t)))
  have mW : Measurable W := by
    apply Measurable.ennreal_ofReal
    exact (record_joint P A id t).comp
      ((show Measurable (fun w : Shift n m × Tape n m => cellShift a w.1) by
        unfold cellShift; fun_prop).prodMk ((measurable_atStage P t).comp measurable_snd))
  let b := fun w : Shift n m × Tape n m => W w * (1 + j*V.indicator (fun _ => (1:ℝ≥0∞)) w)
  have mb : Measurable b := mW.mul (measurable_const.add (measurable_const.mul
    (measurable_const.indicator mV)))
  have fr ω : k*ν ((fun z => (z,ω)) ⁻¹' V) + 1 ≤ (∫⁻ z, b (z,ω) ∂ν) + v := by
    have h := record_event_comparison a (gaussianRecord P A id t (atStage P ω t))
      ((fun z => (z,ω)) ⁻¹' V) (measurable_prodMk_right mV) hrate
    rw [record_length] at h
    exact h
  have mm : Measurable (fun ω => ν ((fun z => (z,ω)) ⁻¹' V)) := measurable_measure_prodMk_right mV
  have bound z : (∫⁻ ω, b (z,ω) ∂μ) ≤ 1 + j*d := by
    let S := Prod.mk z ⁻¹' U
    have mS : MeasurableSet S := measurable_prodMk_left mU
    let f := fun x : Past => 1+j*S.indicator (fun _ => (1:ℝ≥0∞)) x
    have mf : Measurable f := measurable_const.add (measurable_const.mul (measurable_const.indicator mS))
    have eq := gaussian_stage_change P A id (cellShift a z) t f mf
    change _ = ∫⁻ ω, b (z,ω) ∂μ at eq
    rw [← eq]
    let μz := law (gaussianCells (rowColShift A a z))
    let S' := {ω : Tape n m | (z,atStage P ω t) ∈ U}
    have mS' : MeasurableSet S' := (measurable_atStage P t) mS
    change (∫⁻ ω, 1+j*S'.indicator (fun _ => (1:ℝ≥0∞)) ω ∂μz) ≤ _
    rw [lintegral_add_left measurable_const, lintegral_const_mul _ (measurable_const.indicator mS'),
      lintegral_indicator mS']; simp only [lintegral_const,measure_univ,mul_one,
        Measure.restrict_apply_univ,one_mul]
    exact add_le_add_left (mul_le_mul_left' (hd z) _) _
  have hsum := lintegral_mono (μ:=μ) fr
  rw [lintegral_add_right _ measurable_const,lintegral_const_mul _ mm,
    lintegral_add_right _ measurable_const, lintegral_const, lintegral_const,
    measure_univ, mul_one, mul_one] at hsum
  have hs : (∫⁻ ω, ∫⁻ z, b (z,ω) ∂ν ∂μ) = ∫⁻ z, ∫⁻ ω, b (z,ω) ∂μ ∂ν :=
    lintegral_lintegral_swap (by exact (mb.comp measurable_swap).aemeasurable)
  rw [hs] at hsum
  have hb := (lintegral_mono (μ:=ν) bound).trans_eq (show (∫⁻ _ : Shift n m, 1+j*d ∂ν) = 1+j*d by simp)
  have hx := hsum.trans (add_le_add_right hb v)
  rw [add_comm 1 (j*d),add_assoc, add_comm 1 v,←add_assoc] at hx
  exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top hx

/-- A first return by the inclusive deterministic cap with the specified answer property. -/
def returnedBy (P : Rule n m) (t : ℕ) (B : Answer n m → Prop) : Set (Tape n m) :=
  {ω | ∃ s : Fin (t+1), firstStop P s ω ∧ B (P.advice s (atStage P ω s))}

theorem measurable_returnedBy (P : Rule n m) (t : ℕ) {B : Answer n m → Prop}
    (hB : MeasurableSet {x | B x}) : MeasurableSet (returnedBy P t B) := by
  simp only [returnedBy,firstStop,setOf_exists,setOf_and,setOf_forall]
  exact .iUnion fun s => ((stops_measurable P _).inter (.iInter fun j : Fin s =>
    (stops_measurable P j).compl)).inter (((P.advice_m s).comp (measurable_atStage P s)) hB)

/-- The same report must have a large normalized slack except on an event
controlled by the alternative error and the exact horizon entropy cost. -/
theorem capped_small_slack (P : Rule n m) (A : Fin n → Fin m → ℝ) {ε δ : ℝ}
    (hc : globallyCorrect P 1 ε δ) {a : ℝ} (ha : 0<a) (t : ℕ) {rate : ℝ} (hr : 0≤rate) :
    ENNReal.ofReal rate * (ENNReal.ofReal (99/200) *
      law (gaussianCells A) (returnedBy P t (smallSlack A ε a))) ≤
      ENNReal.ofReal (exp rate-1)*ENNReal.ofReal δ + ENNReal.ofReal ((t:ℝ)*a^2) := by
  let F := fun s : Fin (t+1) => fun w : Shift n m × Past =>
    ¬ Good (rowColShift A a w.1) ε (P.advice s (pastPrefix s w.2)).1 (P.advice s (pastPrefix s w.2)).2
  let U := {w : Shift n m × Past | ∃ s : Fin (t+1), pastPrefix s w.2 ∈ firstAtHistory P s ∧ F s w}
  have mU : MeasurableSet U := by
    simp only [U,setOf_exists,setOf_and]
    apply MeasurableSet.iUnion; intro s
    have hp : Measurable (fun w : Shift n m × Past => pastPrefix s w.2) :=
      (measurable_pastPrefix s).comp measurable_snd
    have mx := (P.advice_m s).comp hp
    exact (hp (firstAtHistory_measurable _ _)).inter
      (measurable_pair_valid (B:=fun w : Shift n m × Past => rowColShift A a w.1)
        (by unfold rowColShift; fun_prop) mx.fst mx.snd ε).compl
  have eq (z : Shift n m) (ω : Tape n m) : (z,atStage P ω t) ∈ U ↔
      ω ∈ returnedBy P t (fun x => ¬Good (rowColShift A a z) ε x.1 x.2) := by
    unfold returnedBy U F; simp only [mem_setOf_eq]
    apply exists_congr; intro s
    rw [stage_prefix P ω (Nat.le_of_lt_succ s.isLt), firstAtHistory_iff]
  have hd z : law (gaussianCells (rowColShift A a z)) {ω | (z,atStage P ω t) ∈ U} ≤ ENNReal.ofReal δ := by
    apply (measure_mono ?_).trans (hc _ (gaussianCells _) |>.2)
    intro ω hh
    obtain ⟨s,ht,hg⟩ := (eq z ω).mp hh
    exact ⟨s,ht,hg⟩
  have htransfer := adaptive_shift_risk P A a t U mU hd hr
  apply le_trans (mul_le_mul_left' _ _) htransfer
  let G := returnedBy P t (smallSlack A ε a)
  have mG := measurable_returnedBy P t (measurable_smallSlack A ε a)
  have pointwise (ω : Tape n m) : G.indicator (fun _ => ENNReal.ofReal (99/200)) ω ≤
      normalShifts n m {z | (z,atStage P ω t) ∈ U} := by
    by_cases h : ω ∈ G
    · rw [indicator_of_mem h]
      obtain ⟨s,hs,hg,hh⟩ := h
      let x := P.advice s (atStage P ω s)
      have invalid : 99/200 ≤ (normalShifts n m).real {z | ¬Good (rowColShift A a z) ε x.1 x.2} := by
        rcases hh with ⟨i,hi,hd⟩|⟨j,hj,hd⟩
        · exact small_row_slack_invalidated A hg.1 hg.2.1 hi ha hd
        · exact small_col_slack_invalidated A hg.1 hg.2.1 hj ha hd
      have h' := ENNReal.ofReal_le_ofReal invalid
      rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
      exact h'.trans (measure_mono fun z hz => (eq z ω).mpr ⟨s,hs,hz⟩)
    · simp [indicator_of_not_mem h]
  calc
    _ = ∫⁻ ω, G.indicator (fun _ => ENNReal.ofReal (99/200)) ω ∂law (gaussianCells A) := by
      rw [lintegral_indicator mG]; simp [G]
    _ ≤ _ := lintegral_mono pointwise

/-- Uniform confidence calibration down to arbitrarily small error probabilities. -/
theorem tilt_calibration {δ : ℝ} (hδ : 0<δ) (hmax : δ ≤ 1/10) :
    (exp (log (1/δ)/100)-1)*δ ≤ (103/1000)*(log (1/δ)/100) := by
  let r := log (1/δ)/100
  have hr : 0≤r := div_nonneg (log_nonneg ((one_le_div hδ).mpr (by linarith))) (by norm_num)
  have hy : (δ*exp r)^100=δ^99 := by
    rw [mul_pow,←exp_nat_mul,show (↑(100:ℕ):ℝ)*r = log (1/δ) by dsimp [r]; norm_num; ring,
      exp_log (by positivity)]
    rw [show (100:ℕ)=99+1 by decide,pow_succ]
    field_simp
  have hm : δ*exp r ≤ 103/1000 := by
    apply le_of_not_gt
    intro hn
    have hp := pow_lt_pow_left₀ hn (by norm_num) (by decide : (100:ℕ) ≠ 0)
    rw [hy] at hp
    have hu := pow_le_pow_left₀ hδ.le hmax 99
    have hn' : (1/10:ℝ)^99 ≤ (103/1000:ℝ)^100 := by norm_num
    exact (not_lt_of_ge (hu.trans hn')) hp
  have hh : exp r - 1 ≤ r*exp r := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-r)) (exp_pos r).le
    rw [←exp_add,neg_add_cancel, exp_zero] at h
    linarith
  change (exp r-1)*δ ≤ (103/1000)*r
  exact (mul_le_mul_of_nonneg_right hh hδ.le).trans (by nlinarith [mul_le_mul_of_nonneg_right hm hr])

/-- At a cap N, a perturbation satisfying N a² ≤ log(1/δ)/100000 excludes
small normalized margins with reference probability below 0.211. -/
theorem capped_small_slack_probability (P : Rule n m) (A : Fin n → Fin m → ℝ) {ε δ : ℝ}
    (hc : globallyCorrect P 1 ε δ) (hδ : 0<δ) (hmax : δ ≤ 1/10)
    {a : ℝ} (ha : 0<a) (t : ℕ) (hsize : (t:ℝ)*a^2 ≤ log (1/δ)/100000) :
    (law (gaussianCells A)).real (returnedBy P t (smallSlack A ε a)) < 211/1000 := by
  let r := log (1/δ)/100
  have hr : 0<r := div_pos (log_pos ((one_lt_div hδ).mpr (by linarith))) (by norm_num)
  have ht := capped_small_slack P A hc ha t hr.le
  have hr' : 0≤exp r-1 := sub_nonneg.mpr (one_le_exp hr.le)
  have h := ENNReal.toReal_mono (by finiteness) ht
  rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top] at h
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤99/200),
    ENNReal.toReal_ofReal hr', ENNReal.toReal_ofReal hδ.le,
    ENNReal.toReal_ofReal (by positivity : 0≤(t:ℝ)*a^2),←measureReal_def] at h
  have hh : (t:ℝ)*a^2 ≤ r/1000 := hsize.trans_eq (by dsimp [r]; ring)
  have htilt : (exp r-1)*δ ≤ (103/1000)*r := tilt_calibration hδ hmax
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_left hn hr.le]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
