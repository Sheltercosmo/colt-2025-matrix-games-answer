import MatrixGames.EquilibriumCertificates.TrimmedReportRisk

/-! # Negated transposition of the adaptive observation experiment -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ}

def reflectPast (h : Past) : Past := (h.1, fun t => -h.2 t)

def dualTape (ω : Tape n m) : Tape m n
  | none => ω none
  | some (t,a) => -ω (some (t,a.swap))

theorem measurable_reflectPast : Measurable reflectPast := by unfold reflectPast; fun_prop

theorem measurable_dualTape : Measurable (dualTape (n:=n) (m:=m)) := by
  apply measurable_pi_lambda; intro i; cases i with
  | none => exact measurable_pi_apply _
  | some x => exact (measurable_pi_apply _).neg

@[simp] theorem reflectPast_twice (x : Past) : reflectPast (reflectPast x) = x := by
  ext i <;> simp [reflectPast]

@[simp] theorem dualTape_twice (ω : Tape n m) : dualTape (dualTape ω) = ω := by
  funext i; cases i <;> simp [dualTape]

def dualRule (P : Rule n m) : Rule m n where
  cell t x := (P.cell t (reflectPast x)).swap
  halt t x := P.halt t (reflectPast x)
  advice t x := (P.advice t (reflectPast x)).swap
  cell_m t := measurable_swap.comp ((P.cell_m t).comp measurable_reflectPast)
  halt_m t := (P.halt_m t).comp measurable_reflectPast
  advice_m t := measurable_swap.comp ((P.advice_m t).comp measurable_reflectPast)

theorem dual_stage (P : Rule n m) (ω : Tape m n) (t : ℕ) :
    reflectPast (atStage (dualRule P) ω t) = atStage P (dualTape ω) t := by
  refine Prod.ext ?_ ?_
  · rfl
  induction t with
  | zero => funext j; simp [reflectPast,atStage,history]
  | succ t ih =>
    have eq : reflectPast (atStage (dualRule P) ω t) = atStage P (dualTape ω) t := Prod.ext rfl ih
    funext j
    change -(history (dualRule P) ω (t+1) j) = history P (dualTape ω) (t+1) j
    rw [history,history]
    by_cases hj : j=t
    · subst j
      simp only [Function.update_self]
      change -ω (some (t,(P.cell t (reflectPast (atStage (dualRule P) ω t))).swap)) =
        -ω (some (t,(P.cell t (atStage P (dualTape ω) t)).swap))
      rw [eq]
    · simp only [Function.update_of_ne hj]
      exact congrFun ih j

theorem dual_stops (P : Rule n m) (ω : Tape m n) (t : ℕ) :
    stops (dualRule P) t ω ↔ stops P t (dualTape ω) := by
  change (P.halt t (reflectPast _) = true) ↔ _
  rw [dual_stage]; rfl

theorem dual_firstStop (P : Rule n m) (ω : Tape m n) (t : ℕ) :
    firstStop (dualRule P) t ω ↔ firstStop P t (dualTape ω) := by simp [firstStop,dual_stops]

theorem dual_advice (P : Rule n m) (ω : Tape m n) (t : ℕ) :
    (dualRule P).advice t (atStage (dualRule P) ω t) = (P.advice t (atStage P (dualTape ω) t)).swap := by
  change (P.advice t (reflectPast _)).swap = _; rw [dual_stage]

theorem dual_count (P : Rule n m) (ω : Tape m n) : count (dualRule P) ω = count P (dualTape ω) := by
  classical
  unfold count
  apply tsum_congr; intro t
  have h : (∀ j : Fin (t+1), ¬stops (dualRule P) j ω) ↔ ∀ j : Fin (t+1), ¬stops P j (dualTape ω) :=
    forall_congr' fun j => not_congr (dual_stops P ω j)
  exact if_congr h rfl rfl

def dualCells {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) : CellLaws (dual A) c where
  marginal a := (E.marginal a.swap).map (fun x : ℝ => -x)
  probability a := by haveI := E.probability a.swap; exact isProbabilityMeasure_map measurable_neg.aemeasurable
  mean a := by
    rw [integral_map measurable_neg.aemeasurable
      (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable,integral_neg,E.mean]
    rfl
  proxy a := by
    let v := A a.2 a.1
    let μ := E.marginal a.swap
    have h := E.proxy a.swap
    have eq (z t : ℝ) : t*(-z-dual A a.1 a.2) = (-t)*(z-v) := by dsimp [dual,v]; ring
    constructor
    · intro t
      rw [integrable_map_measure (show Measurable (fun x : ℝ => exp (t*(x-dual A a.1 a.2))) by fun_prop).aestronglyMeasurable measurable_neg.aemeasurable]
      change Integrable (fun z : ℝ => exp (t*(-z-dual A a.1 a.2))) μ
      simp_rw [eq]; exact h.integrable_exp_mul (-t)
    · intro t
      rw [mgf,integral_map measurable_neg.aemeasurable
        (show Measurable (fun x : ℝ => exp (t*(x-dual A a.1 a.2))) by fun_prop).aestronglyMeasurable]
      simp_rw [eq]
      simpa [mgf,neg_sq] using h.mgf_le (-t)

/-- Negation and coordinate transposition push the entire product law forward,
including the unaltered private random seed. -/
theorem dual_law {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) :
    (law E).map dualTape = law (dualCells E) := by
  let k : Index m n ≃ Index n m := Equiv.optionCongr (Equiv.prodCongr (Equiv.refl ℕ) (Equiv.prodComm _ _))
  let f : Index m n → ℝ → ℝ := fun u => match u with
    | none => id
    | some _ => fun x => -x
  have hf u : Measurable (f u) := by cases u <;> first | exact measurable_id | exact measurable_neg
  have he u ω : dualTape ω u = f u (ω (k u)) := by cases u <;> rfl
  have hind := ((independent_coordinates E).precomp k.injective).comp f hf
  have marg u : (distribution E (k u)).map (f u) = distribution (dualCells E) u := by
    cases u with
    | none => exact Measure.map_id
    | some a => rfl
  apply Measure.eq_infinitePi
  intro S B hB
  rw [Measure.map_apply measurable_dualTape (MeasurableSet.pi S.countable_toSet hB)]
  have eq : dualTape ⁻¹' pi (↑S) B = ⋂ i∈S, (fun ω : Tape n m => f i (ω (k i))) ⁻¹' B i := by
    ext ω; simp [Set.mem_pi,he]
  rw [eq]
  refine (hind.measure_inter_preimage_eq_mul S hB).trans ?_
  apply Finset.prod_congr rfl; intro i hi
  rw [←marg i, Measure.map_apply (hf i) (hB i hi), ←marginal_map E (k i),
    Measure.map_apply (measurable_pi_apply (k i) : Measurable (fun ω : Tape n m => ω (k i))) ((hf i) (hB i hi))]
  rfl

theorem dual_expected (P : Rule n m) {B : Fin m → Fin n → ℝ} {c : ℝ≥0} (E : CellLaws B c) :
    expected (dualRule P) E = expected P (dualCells E) := by
  rw [expected,expected,←dual_law E,lintegral_map (measurable_count P) measurable_dualTape]
  exact lintegral_congr (dual_count P)

theorem dual_correct {P : Rule n m} {c : ℝ≥0} {ε δ : ℝ} (hc : globallyCorrect P c ε δ) :
    globallyCorrect (dualRule P) c ε δ := by
  intro B E
  have h := hc (dual B) (dualCells E)
  constructor
  · have mS : MeasurableSet {ω | ∃ t, stops P t ω} := by
      rw [setOf_exists]; exact .iUnion fun t => stops_measurable P t
    have ha := h.1
    rw [← dual_law E] at ha
    exact ((ae_map_iff (μ:=law E) measurable_dualTape.aemeasurable mS).mp ha).mono
      (fun ω hw => by obtain ⟨t,ht⟩ := hw; exact ⟨t,(dual_stops P ω t).mpr ht⟩)
  · have eq : error (dualRule P) B ε = dualTape ⁻¹' error P (dual B) ε := by
      ext ω
      change (∃ t, firstStop (dualRule P) t ω ∧ _) ↔ ∃ t, firstStop P t (dualTape ω) ∧ _
      apply exists_congr; intro t; rw [dual_firstStop,dual_advice]
      apply and_congr_right; intro _
      apply not_congr
      constructor
      · exact good_dual
      · intro hg; simpa only [dual_dual] using good_dual hg
    rw [eq,←Measure.map_apply measurable_dualTape (measurable_error P _ _),dual_law]
    exact h.2

private theorem pointwise_dual_le (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) :
    pointwise (dual A) c ε δ ≤ pointwise A c ε δ := by
  apply le_iInf; intro P
  apply pointwise_le (dual_correct P.2); intro F
  rw [dual_expected]
  have h {B : Fin n → Fin m → ℝ} (hb : B=A) (E : CellLaws B c) :
      expected P.1 E ≤ ⨆ D : CellLaws A c, expected P.1 D := by
    subst B; exact le_iSup _ E
  exact h (dual_dual A) (dualCells F)

/-- Full equivalence of the pointwise adaptive sampling problem under payoff
negation and player transposition, for all admissible noise laws. -/
theorem pointwise_dual (A : Fin n → Fin m → ℝ) (c : ℝ≥0) (ε δ : ℝ) :
    pointwise (dual A) c ε δ = pointwise A c ε δ := by
  apply le_antisymm (pointwise_dual_le A c ε δ)
  simpa only [dual_dual] using pointwise_dual_le (dual A) c ε δ

theorem dual_gaussian_law (A : Fin n → Fin m → ℝ) :
    (law (gaussianCells A)).map dualTape = law (gaussianCells (dual A)) := by
  rw [dual_law]
  apply congrArg law
  cases A' : gaussianCells (dual A) with
  | mk ma pr me sub =>
    have marg (u : Cell m n) :
        (dualCells (gaussianCells A)).marginal u = (gaussianCells (dual A)).marginal u := by
      change (gaussianReal (A u.2 u.1) 1).map (fun y : ℝ => -y) = gaussianReal (-(A u.2 u.1)) 1
      simpa using gaussianReal_map_const_mul (μ:=A u.2 u.1) (v:=1) (-1)
    rw [A'] at marg
    exact CellLaws.mk.injEq .. |>.mpr (funext marg)

theorem dual_gaussian_expected (P : Rule n m) (A : Fin n → Fin m → ℝ) :
    expected (dualRule P) (gaussianCells (dual A)) = expected P (gaussianCells A) := by
  rw [expected, expected, ←dual_gaussian_law,lintegral_map (measurable_count _) measurable_dualTape]
  exact lintegral_congr fun ω => by rw [dual_count,dualTape_twice]

/-- Every measurable first-report event has its exact transposed Gaussian
probability; this also permits history-dependent stopping rules. -/
theorem dual_returned_probability (P : Rule n m) (A : Fin n → Fin m → ℝ)
    (t : ℕ) {B : Answer m n → Prop} (hm : MeasurableSet {x | B x}) :
    (law (gaussianCells (dual A))) (returnedBy (dualRule P) t B) =
      (law (gaussianCells A)) (returnedBy P t fun x => B x.swap) := by
  rw [←dual_gaussian_law, Measure.map_apply measurable_dualTape (measurable_returnedBy _ _ hm)]
  congr 1
  ext ω
  change (∃ s : Fin (t+1), firstStop (dualRule P) s (dualTape ω) ∧ _) ↔ _
  unfold returnedBy
  simp only [mem_setOf_eq,dual_firstStop,dual_advice,dualTape_twice]

theorem dual_colSlack (A : Fin n → Fin m → ℝ) (ε : ℝ) (x : Answer n m) (i : Fin n) :
    colSlack (dual A) ε x.2 x.1 i = rowSlack A ε x.1 x.2 i := by
  simpa only [dual_dual] using (dual_rowSlack (dual A) ε x.swap i).symm

theorem dual_footprint_card (x : Answer n m) :
    (exposedCells x.swap).card = (exposedCells x).card := by
  rw [exposedCells_card,exposedCells_card]
  have hp : (support x.1).card ≤ n := by simpa using Finset.card_le_univ (support x.1)
  have hq : (support x.2).card ≤ m := by simpa using Finset.card_le_univ (support x.2)
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [cellCount_formula hq,cellCount_formula hp]
  simp [add_comm,Nat.mul_comm]

theorem dual_good_iff (A : Fin n → Fin m → ℝ) (ε : ℝ) (x : Answer n m) :
    Good (dual A) ε x.2 x.1 ↔ Good A ε x.1 x.2 := by
  constructor
  · intro h; simpa only [dual_dual] using good_dual h
  · exact good_dual

theorem dual_robust_iff (A : Fin n → Fin m → ℝ) (ε a : ℝ) (k : ℕ) (x : Answer n m) :
    robustReport (dual A) ε a k x.swap ↔ robustReport A ε a k x := by
  simp only [robustReport,smallSlack,Prod.fst_swap,Prod.snd_swap,dual_good_iff,
    dual_footprint_card,dual_rowSlack,dual_colSlack,or_comm]

theorem measurable_robustReport (A : Fin n → Fin m → ℝ) (ε a : ℝ) (k : ℕ) :
    MeasurableSet {x : Answer n m | robustReport A ε a k x} := by
  simp only [robustReport,setOf_and]
  refine (measurable_pair_valid measurable_const measurable_fst measurable_snd ε).inter
    (MeasurableSet.inter ?_ (measurable_smallSlack _ _ _).compl)
  simpa only [←not_le] using (measurable_large (n:=n) (m:=m) k).compl

/-- Exact identity on the original Gaussian records. A heavy-column event is
the heavy-row event for the same procedure run on the signed transposed game. -/
theorem dual_heavy_report (P : Rule n m) (A : Fin n → Fin m → ℝ) (ε a b : ℝ) (k t : ℕ) :
    (law (gaussianCells (dual A))).real (returnedBy (dualRule P) t fun y =>
      robustReport (dual A) ε a k y ∧ b < rowMarginMass (dual A) ε y) =
    (law (gaussianCells A)).real (returnedBy P t fun x =>
      robustReport A ε a k x ∧ b < colMarginMass A ε x) := by
  let B := fun y : Answer m n => robustReport (dual A) ε a k y ∧ b < rowMarginMass (dual A) ε y
  have hm : MeasurableSet {y | B y} := (measurable_robustReport ..).inter
    (measurableSet_lt measurable_const (measurable_rowMarginMass ..))
  unfold Measure.real
  rw [dual_returned_probability P A t (B:=B) hm]
  simp only [B,dual_robust_iff,rowMarginMass,colMarginMass,Prod.fst_swap,Prod.snd_swap,dual_rowSlack]

/-- Strategy certificates on the dual return actual strategies on the original
board with precisely the same discrete and precision costs. -/
def dualStrict {A : Fin n → Fin m → ℝ} {ε : ℝ} (x : StrictAnswer A ε) : StrictAnswer (dual A) ε where
  p := x.q
  q := x.p
  rowStrategy := x.colStrategy
  colStrategy := x.rowStrategy
  rowStrict j h := by rw [dual_rowSlack A ε (x.p,x.q)]; exact x.colStrict j h
  colStrict i h := by rw [dual_colSlack A ε (x.p,x.q)]; exact x.rowStrict i h

theorem dual_strict_cost {A : Fin n → Fin m → ℝ} {ε : ℝ} (x : StrictAnswer A ε) (η : ℝ) :
    footprint (dualStrict x) = footprint x ∧ precision η (dualStrict x) = precision η x := by
  refine ⟨?_,?_⟩
  · rw [←exposedCells_card_strict (dualStrict x),←exposedCells_card_strict x]
    exact dual_footprint_card (x.p,x.q)
  · unfold precision
    change ENNReal.ofReal (η^2*(rowMarginMass (dual A) ε (x.q,x.p) +
        colMarginMass (dual A) ε (x.q,x.p))) = _
    simp only [rowMarginMass,colMarginMass,dual_rowSlack A ε (x.p,x.q),dual_colSlack A ε (x.p,x.q)]
    rw [add_comm]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
