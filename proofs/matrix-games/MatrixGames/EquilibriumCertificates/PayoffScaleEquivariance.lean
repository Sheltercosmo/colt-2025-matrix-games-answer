import MatrixGames.EquilibriumCertificates.CellCoverageLowerBounds
import MatrixGames.EquilibriumCertificates.WeightedBlockContrast

/-! # Positive changes of payoff units

Scaling every observed payoff scales the proxy and tolerance together. The
private seed, selected actions, first answer, and query count couple exactly.
The same change of units carries every strict certificate to one with equal
precision and equal support footprint. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Set Real BlockContrast
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ}

def scaleBoard (k : ℝ) (A : Fin n → Fin m → ℝ) := fun i j => k*A i j

theorem rowPay_scale (k : ℝ) (A : Fin n → Fin m → ℝ) (q : Fin m → ℝ) (i : Fin n) :
    rowPay (scaleBoard k A) q i=k*rowPay A q i := by simp [scaleBoard,rowPay,Finset.mul_sum,mul_assoc]
theorem colPay_scale (k : ℝ) (A : Fin n → Fin m → ℝ) (p : Fin n → ℝ) (j : Fin m) :
    colPay (scaleBoard k A) p j=k*colPay A p j := by
  simp only [scaleBoard,colPay,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
theorem baseline_scale (k : ℝ) (A : Fin n → Fin m → ℝ) (p : Fin n → ℝ) (q : Fin m → ℝ) :
    baseline (scaleBoard k A) p q=k*baseline A p q := by
  simp only [baseline,rowPay_scale,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

theorem good_scale {k : ℝ} (hk : 0<k) (A : Fin n → Fin m → ℝ) (ε : ℝ)
    (p : Fin n → ℝ) (q : Fin m → ℝ) :
    Good (scaleBoard k A) (k*ε) p q ↔ Good A ε p q := by
  simp only [Good,rowPay_scale,colPay_scale,baseline_scale,←mul_sub,mul_le_mul_iff_of_pos_left hk]

def scaleTape (k : ℝ) (ω : Tape n m) : Tape n m
  | none => ω none
  | some u => k*ω (some u)

def scalePast (k : ℝ) (x : Past) : Past := (x.1,fun j => k*x.2 j)

theorem measurable_scaleTape (k : ℝ) : Measurable (scaleTape (n:=n) (m:=m) k) := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | none => exact measurable_pi_apply _
  | some u => exact (measurable_pi_apply _).const_mul _

theorem measurable_scalePast (k : ℝ) : Measurable (scalePast k) := by unfold scalePast; fun_prop

def scaledRule (k : ℝ) (P : Rule n m) : Rule n m where
  cell t := P.cell t ∘ scalePast k
  halt t := P.halt t ∘ scalePast k
  advice t := P.advice t ∘ scalePast k
  cell_m t := (P.cell_m t).comp (measurable_scalePast k)
  halt_m t := (P.halt_m t).comp (measurable_scalePast k)
  advice_m t := (P.advice_m t).comp (measurable_scalePast k)

theorem scaled_stage (k : ℝ) (P : Rule n m) (ω : Tape n m) (t : ℕ) :
    scalePast k (atStage (scaledRule k P) ω t) = atStage P (scaleTape k ω) t := by
  refine Prod.ext rfl ?_
  induction t with
  | zero => funext j; simp [scalePast,atStage,history]
  | succ t ih =>
    have eq : scalePast k (atStage (scaledRule k P) ω t) = atStage P (scaleTape k ω) t := Prod.ext rfl ih
    funext j
    change k*history (scaledRule k P) ω (t+1) j = history P (scaleTape k ω) (t+1) j
    rw [history,history]
    by_cases hj : j=t
    · subst j
      simp only [Function.update_self]
      change k*ω (some (t,P.cell t (scalePast k (atStage (scaledRule k P) ω t)))) =
        k*ω (some (t,P.cell t (atStage P (scaleTape k ω) t)))
      rw [eq]
    · simp only [Function.update_of_ne hj]
      exact congrFun ih j

theorem scaled_stops (k : ℝ) (P : Rule n m) (ω : Tape n m) (t : ℕ) :
    stops (scaledRule k P) t ω ↔ stops P t (scaleTape k ω) := by
  change P.halt t (scalePast k _)=true ↔ _
  rw [scaled_stage]; rfl

theorem scaled_count (k : ℝ) (P : Rule n m) (ω : Tape n m) :
    count (scaledRule k P) ω = count P (scaleTape k ω) := by
  classical
  unfold count
  simp_rw [scaled_stops]

def scaledCells {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (k : ℝ) (E : CellLaws A c) :
    CellLaws (scaleBoard k A) (sqNN k*c) where
  marginal i := (E.marginal i).map (fun z : ℝ => k*z)
  probability i := by
    letI := E.probability i
    exact isProbabilityMeasure_map (show Measurable (fun x : ℝ => k*x) by fun_prop).aemeasurable
  mean i := by
    rw [integral_map (show Measurable (fun x : ℝ => k*x) by fun_prop).aemeasurable
      (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable]
    exact (integral_const_mul k id).trans (congrArg (k*·) (E.mean i))
  proxy i := by
    let b := A i.1 i.2
    let z := fun x : ℝ => k*x
    have zm : Measurable z := measurable_id.const_mul k
    let g := fun y : ℝ => y-k*b
    have h : HasSubgaussianMGF (g ∘ z) (sqNN k*c) (E.marginal i) :=
      (scale_mgf (E.proxy i) k).congr (Filter.Eventually.of_forall (fun x => by dsimp [g,z,b]; ring))
    change HasSubgaussianMGF g _ ((E.marginal i).map z)
    constructor
    · intro t
      rw [integrable_map_measure (show Measurable (fun y => exp (t*g y)) by dsimp [g]; fun_prop).aestronglyMeasurable
        zm.aemeasurable]
      exact h.integrable_exp_mul t
    · intro t
      rw [mgf_map zm.aemeasurable
        (show Measurable (fun y => exp (t*g y)) by dsimp [g]; fun_prop).aestronglyMeasurable]
      exact h.mgf_le t

theorem scaled_law {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (k : ℝ) (E : CellLaws A c) :
    (law E).map (scaleTape k) = law (scaledCells k E) := by
  let f : Index n m → ℝ → ℝ := fun i => match i with | none => id | some _ => fun z => k*z
  have hf (i : Index n m) : Measurable (f i) := by
    cases i with
    | none => exact measurable_id
    | some _ => exact measurable_id.const_mul k
  have marg (i : Index n m) : (distribution E i).map (f i) = distribution (scaledCells k E) i := by
    cases i with
    | none => exact Measure.map_id
    | some _ => rfl
  apply Measure.eq_infinitePi
  intro S s ms
  rw [Measure.map_apply (measurable_scaleTape k) (MeasurableSet.pi S.countable_toSet ms)]
  have eq : scaleTape k ⁻¹' pi (↑S) s = pi (↑S) (fun i => f i ⁻¹' s i) := by
    ext ω
    simp only [mem_preimage,mem_pi]
    exact forall_congr' fun i => forall_congr' fun _ => by cases i <;> rfl
  rw [eq,law,Measure.infinitePi_pi _ (fun i hi => (ms i hi).preimage (hf i))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [←marg,Measure.map_apply (hf i) (ms i hi)]

theorem scaled_expected (k : ℝ) (P : Rule n m) {A : Fin n → Fin m → ℝ} {c : ℝ≥0}
    (E : CellLaws A c) : expected (scaledRule k P) E = expected P (scaledCells k E) := by
  rw [expected,expected,←scaled_law,lintegral_map (measurable_count P) (measurable_scaleTape k)]
  exact lintegral_congr (scaled_count k P)

theorem scaled_correct {k : ℝ} (hk : 0<k) {P : Rule n m} {c : ℝ≥0} {ε δ : ℝ}
    (ok : globallyCorrect P (sqNN k*c) (k*ε) δ) :
    globallyCorrect (scaledRule k P) c ε δ := by
  intro B E
  obtain ⟨term,invalid⟩ := ok (scaleBoard k B) (scaledCells k E)
  constructor
  · have sm : MeasurableSet {ω | ∃ t, stops P t ω} := by
      rw [setOf_exists]; exact .iUnion fun t => stops_measurable P t
    rw [←scaled_law] at term
    exact ((ae_map_iff (μ:=law E) (measurable_scaleTape k).aemeasurable sm).mp term).mono
      (fun ω s => by obtain ⟨t,ht⟩ := s; exact ⟨t,(scaled_stops k P ω t).mpr ht⟩)
  · have eq : error (scaledRule k P) B ε = scaleTape k ⁻¹' error P (scaleBoard k B) (k*ε) := by
      ext ω
      change (∃ t, firstStop (scaledRule k P) t ω ∧ _) ↔ ∃ t, firstStop P t (scaleTape k ω) ∧ _
      apply exists_congr; intro t
      simp only [firstStop,scaled_stops,good_scale hk]
      change (_ ∧ ¬Good B ε (P.advice t (scalePast k (atStage (scaledRule k P) ω t))).1
        (P.advice t (scalePast k (atStage (scaledRule k P) ω t))).2) ↔ _
      rw [scaled_stage]
    rw [eq,←Measure.map_apply (measurable_scaleTape k) (measurable_error P _ _),scaled_law]
    exact invalid

theorem pointwise_scale_le (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) {k : ℝ} (hk : 0<k) :
    pointwise A c ε δ ≤ pointwise (scaleBoard k A) (sqNN k*c) (k*ε) δ := by
  apply le_iInf
  intro P
  apply pointwise_le (scaled_correct hk P.2)
  intro E
  rw [scaled_expected]
  exact le_iSup _ _

theorem pointwise_scale (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) {k : ℝ} (hk : 0<k) :
    pointwise (scaleBoard k A) (sqNN k*c) (k*ε) δ = pointwise A c ε δ := by
  have inv := pointwise_scale_le (scaleBoard k A) (sqNN k*c) (k*ε) δ (inv_pos.mpr hk)
  have eq : scaleBoard k⁻¹ (scaleBoard k A)=A := by ext; simp [scaleBoard,←mul_assoc,hk.ne']
  have nois : sqNN k⁻¹*(sqNN k*c) = c := by ext; simp [sqNN,inv_pow,←mul_assoc,hk.ne']
  rw [eq,nois,←mul_assoc,inv_mul_cancel₀ hk.ne',one_mul] at inv
  exact le_antisymm inv (pointwise_scale_le A c ε δ hk)

theorem rowSlack_scale (k : ℝ) (A : Fin n → Fin m → ℝ) (ε : ℝ)
    (p : Fin n → ℝ) (q : Fin m → ℝ) (i : Fin n) :
    rowSlack (scaleBoard k A) (k*ε) p q i = k*rowSlack A ε p q i := by
  simp only [rowSlack,baseline_scale,rowPay_scale]; ring

theorem colSlack_scale (k : ℝ) (A : Fin n → Fin m → ℝ) (ε : ℝ)
    (p : Fin n → ℝ) (q : Fin m → ℝ) (j : Fin m) :
    colSlack (scaleBoard k A) (k*ε) p q j = k*colSlack A ε p q j := by
  simp only [colSlack,baseline_scale,colPay_scale]; ring

def strictScaleEquiv {A : Fin n → Fin m → ℝ} {ε k : ℝ} (hk : 0<k) :
    StrictAnswer A ε ≃ StrictAnswer (scaleBoard k A) (k*ε) where
  toFun x := ⟨x.p,x.q,x.rowStrategy,x.colStrategy,
    fun i hi => (rowSlack_scale ..) ▸ mul_pos hk (x.rowStrict i hi),
    fun j hj => (colSlack_scale ..) ▸ mul_pos hk (x.colStrict j hj)⟩
  invFun x := ⟨x.p,x.q,x.rowStrategy,x.colStrategy,
    fun i hi => by have hs := x.rowStrict i hi; rw [rowSlack_scale] at hs; exact pos_of_mul_pos_right hs hk.le,
    fun j hj => by have hs := x.colStrict j hj; rw [colSlack_scale] at hs; exact pos_of_mul_pos_right hs hk.le⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem footprint_scale {A : Fin n → Fin m → ℝ} {ε k : ℝ} (hk : 0<k) (x : StrictAnswer A ε) :
    footprint (strictScaleEquiv hk x) = footprint x := rfl

theorem precision_scale {A : Fin n → Fin m → ℝ} {ε k : ℝ} (hk : 0<k)
    (η : ℝ) (x : StrictAnswer A ε) :
    precision (k*η) (strictScaleEquiv hk x) = precision η x := by
  have cancel (w s : ℝ) : (k*η)^2 * (w/(k*s)^2)=η^2*(w/s^2) := by
    by_cases hs : s=0
    · simp [hs]
    · field_simp [hs,hk.ne']; ring
  apply congrArg ENNReal.ofReal
  change (k*η)^2*((∑ i, if x.p i<1 then (1-x.p i)^2/(rowSlack (scaleBoard k A) (k*ε) x.p x.q i)^2 else 0) +
    ∑ j, if x.q j<1 then (1-x.q j)^2/(colSlack (scaleBoard k A) (k*ε) x.p x.q j)^2 else 0) = _
  simp only [rowSlack_scale,colSlack_scale,mul_add,Finset.mul_sum,mul_ite,mul_zero]
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i _
  all_goals split <;> first | rfl | exact cancel _ _

theorem envelope_scale {A : Fin n → Fin m → ℝ} {ε k : ℝ} (hk : 0<k) (η : ℝ) (L : ℝ≥0∞) :
    (⨅ y : StrictAnswer (scaleBoard k A) (k*ε), (footprint y:ℝ≥0∞)+L*precision (k*η) y) =
      (⨅ x : StrictAnswer A ε, (footprint x:ℝ≥0∞)+L*precision η x) := by
  let e := strictScaleEquiv (A:=A) (ε:=ε) hk
  apply le_antisymm
  · apply le_iInf
    intro x
    have eq : (footprint (e x):ℝ≥0∞)+L*precision (k*η) (e x) = (footprint x:ℝ≥0∞)+L*precision η x := by
      rw [show precision (k*η) (e x) = precision η x from precision_scale hk η x]
      rfl
    exact (iInf_le _ (e x)).trans_eq eq
  · apply le_iInf
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [show precision (k*η) (e x) = precision η x from precision_scale hk η x]
    exact iInf_le _ x

def normalizedBoard (A : Fin n → Fin m → ℝ) (c : ℝ≥0) := fun i j => A i j/Real.sqrt c

theorem pointwise_normalize (A : Fin n → Fin m → ℝ) {c : ℝ≥0} (hc : 0<c) (ε δ : ℝ) :
    pointwise (normalizedBoard A c) 1 (ε/Real.sqrt c) δ = pointwise A c ε δ := by
  have p : 0<Real.sqrt c := Real.sqrt_pos.mpr (by exact_mod_cast hc)
  have b : scaleBoard (Real.sqrt c) (normalizedBoard A c)=A := by ext; dsimp [scaleBoard,normalizedBoard]; field_simp
  have noise : sqNN (Real.sqrt c)*1=c := by ext; simp [sqNN,Real.sq_sqrt c.coe_nonneg]
  have he : Real.sqrt c * (ε/Real.sqrt c)=ε := by field_simp
  simpa only [b,noise,he] using (pointwise_scale (normalizedBoard A c) 1 (ε/Real.sqrt c) δ p).symm

theorem envelope_normalize (A : Fin n → Fin m → ℝ) {c : ℝ≥0} (hc : 0<c) (ε : ℝ) (L : ℝ≥0∞) :
    (⨅ x : StrictAnswer (normalizedBoard A c) (ε/Real.sqrt c), (footprint x:ℝ≥0∞)+L*precision 1 x) =
      (⨅ y : StrictAnswer A ε, (footprint y:ℝ≥0∞)+L*precision (Real.sqrt c) y) := by
  have p : 0<Real.sqrt c := Real.sqrt_pos.mpr (by exact_mod_cast hc)
  have b : scaleBoard (Real.sqrt c) (normalizedBoard A c)=A := by ext; dsimp [scaleBoard,normalizedBoard]; field_simp
  have he : Real.sqrt c * (ε/Real.sqrt c)=ε := by field_simp
  have same {D F : Fin n → Fin m → ℝ} {u v : ℝ} (d : D=F) (e : u=v) :
      (⨅ y : StrictAnswer D u, (footprint y:ℝ≥0∞)+L*precision (Real.sqrt c) y) =
      (⨅ y : StrictAnswer F v, (footprint y:ℝ≥0∞)+L*precision (Real.sqrt c) y) := by subst F; subst v; rfl
  exact (by simpa only [mul_one] using
    (envelope_scale (A:=normalizedBoard A c) (ε:=ε/Real.sqrt c) p 1 L).symm :
    _ = ⨅ y : StrictAnswer (scaleBoard (Real.sqrt c) (normalizedBoard A c)) (Real.sqrt c*(ε/Real.sqrt c)),
      (footprint y:ℝ≥0∞)+L*precision (Real.sqrt c) y).trans (same b he)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
