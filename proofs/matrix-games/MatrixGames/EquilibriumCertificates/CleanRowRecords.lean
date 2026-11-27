import MatrixGames.EquilibriumCertificates.PaddedGaussianReports
import MatrixGames.EquilibriumCertificates.GaussianExtractionEvent
import MatrixGames.EquilibriumCertificates.EvidenceExceptionalSet
import MatrixGames.EquilibriumCertificates.GaussianScoreMoments
import MatrixGames.EquilibriumCertificates.GatedSampling

/-! # A positive-mass set of padded reference records for the row extraction -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Augmentation
open MeasureTheory ProbabilityTheory Real Set
open MatrixGames.EquilibriumCertificates
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

abbrev rowRecord (P : Rule n m) (f : Answer n m) (H : ℕ) (s : ℝ) (A : Fin n → Fin m → ℝ) (x : Past) :=
  gaussianRecord (savedRule P f H s) A Prod.fst (H+capacity s n) x

def rowEvidence (P : Rule n m) (f : Answer n m) (H : ℕ) (s : ℝ) (A : Fin n → Fin m → ℝ)
    (h : ℝ) (i : Fin n) (x : Past) : ℝ :=
  let xs := rowRecord P f H s A x
  spikeSlabEvidence h (recordCount xs i) (recordSum xs i)

/-- All conditions hold on the same observable history at the padded horizon. -/
structure CleanRow (P : Rule n m) (f : Answer n m) (H k : ℕ) (s : ℝ) (A : Fin n → Fin m → ℝ)
    (ε a b h L r : ℝ) (x : Past) : Prop where
  returned : genuine P H x
  robust : robustReport A ε a k (savedPair P f H x)
  heavy : b < rowMarginMass A ε (savedPair P f H x)
  product : exp (-L/50) ≤ ∏ i, rowEvidence P f H s A h i x
  channels : ∀ i, rowEvidence P f H s A h i x ≤ exp (L/50)
  scores : ∑ i, (recordSum (rowRecord P f H s A x) i)^2 ≤ 1000*(H+capacity s n : ℕ)
  baseline : |savedEstimate P f H s (fun i => A i 0) x| ≤ r/4

def cleanRow (P : Rule n m) (f : Answer n m) (H k : ℕ) (s : ℝ) (A : Fin n → Fin m → ℝ)
    (ε a b h L r : ℝ) : Set Past := {x | CleanRow P f H k s A ε a b h L r x}

omit [NeZero n] [NeZero m] in
private theorem count_meas (Q : Rule n m) (A : Fin n → Fin m → ℝ) (t : ℕ) (i : Fin n) :
    Measurable (fun x => recordCount (gaussianRecord Q A Prod.fst t x) i) := by
  classical
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    let a := fun x => Q.cell t (pastPrefix t x)
    have am : Measurable a := (Q.cell_m t).comp (measurable_pastPrefix t)
    have be : MeasurableSet {x | i=(a x).1} :=
      am (Set.toFinite {b : Cell n m | i=b.1}).measurableSet
    have old := ih.comp (measurable_pastPrefix t)
    convert (old.add_const 1).ite be old using 1
    · funext x
      by_cases e : i=(a x).1
      · simp only [gaussianRecord,recordCount,Function.comp_apply,if_pos e]
        change Function.update _ (a x).1 _ i = _
        rw [e,Function.update_self]
      · simp only [gaussianRecord,recordCount,Function.comp_apply,if_neg e]
        exact Function.update_of_ne e _ _
    · exact fun _ => inferInstance

theorem rowEvidence_measurable (P : Rule n m) (f : Answer n m) (H : ℕ) (s : ℝ) (A : Fin n → Fin m → ℝ)
    {h : ℝ} (hh : 0<h) (i : Fin n) : Measurable (rowEvidence P f H s A h i) := by
  let Q := savedRule P f H s
  let t := H+capacity s n
  let z := fun x => recordSum (gaussianRecord Q A Prod.fst t x) i
  let k := fun x => recordCount (gaussianRecord Q A Prod.fst t x) i
  have zm : Measurable z := measurable_record_score Q A Prod.fst t i
  have km : Measurable k := count_meas Q A t i
  let F := fun w : ℝ × Past => ENNReal.ofReal (exp (w.1*z w.2-(k w.2:ℝ)*w.1^2/2))
  have fm : Measurable F := by unfold F; fun_prop
  haveI := gaussianShiftPrior_probability h hh
  have eq (x : Past) : ENNReal.ofReal (rowEvidence P f H s A h i x) =
      ∫⁻ v, F (v,x) ∂gaussianShiftPrior h := by
    have e := gaussianShiftPrior_evidence h hh _ _ (no_data_zero_sum (gaussianRecord Q A Prod.fst t x) i)
    change ENNReal.ofReal (spikeSlabEvidence h (k x) (z x)) = _
    rw [←e]
    exact ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (e.trans_ne (spikeSlab_pos _ hh _ _).ne')) (ae_of_all _ (fun v => (exp_pos _).le))
  have pm := fm.lintegral_prod_left' (μ:=gaussianShiftPrior h)
  have em : Measurable (fun x => ENNReal.ofReal (rowEvidence P f H s A h i x)) := by
    simpa only [eq] using pm
  have cancel (x) : (ENNReal.ofReal (rowEvidence P f H s A h i x)).toReal = rowEvidence P f H s A h i x :=
    ENNReal.toReal_ofReal (spikeSlab_pos h hh _ _).le
  simpa only [Function.comp_def,cancel] using ENNReal.measurable_toReal.comp em

omit [NeZero n] [NeZero m] in
private theorem robust_meas (A : Fin n → Fin m → ℝ) (ε a : ℝ) (k : ℕ) :
    MeasurableSet {x | robustReport A ε a k x} := by
  have sz : MeasurableSet {x : Answer n m | (exposedCells x).card < k} := by
    simpa only [Set.compl_setOf,not_le] using (measurable_large (n:=n) (m:=m) k).compl
  exact (measurable_good A ε measurable_fst measurable_snd).inter
    (sz.inter (measurable_smallSlack A ε a).compl)

theorem cleanRow_measurable (P : Rule n m) (f : Answer n m) (H k : ℕ) (s : ℝ) (A : Fin n → Fin m → ℝ)
    (ε a b h L r : ℝ) (hh : 0<h) : MeasurableSet (cleanRow P f H k s A ε a b h L r) := by
  let q := savedRule P f H s
  let t := H+capacity s n
  have M := rowEvidence_measurable P f H s A hh
  have spl : MeasurableSet {x | CleanRow P f H k s A ε a b h L r x} := by
    have pred : (fun x => CleanRow P f H k s A ε a b h L r x) = (fun x =>
      genuine P H x ∧ robustReport A ε a k (savedPair P f H x) ∧
      b < rowMarginMass A ε (savedPair P f H x) ∧ exp (-L/50) ≤ ∏ i, rowEvidence P f H s A h i x ∧
      (∀ i, rowEvidence P f H s A h i x ≤ exp (L/50)) ∧
      (∑ i, (recordSum (rowRecord P f H s A x) i)^2) ≤ 1000*(t:ℝ) ∧
      |savedEstimate P f H s (fun i => A i 0) x| ≤ r/4) := by
      funext x; apply propext
      exact ⟨fun w => ⟨w.returned,w.robust,w.heavy,w.product,w.channels,w.scores,w.baseline⟩,
        fun ⟨u,v,w,z,y,j,e⟩ => ⟨u,v,w,z,y,j,e⟩⟩
    rw [pred]
    simp only [setOf_and,setOf_forall]
    exact (measurable_genuine P H).inter (((measurable_savedPair P f H) (robust_meas A ε a k)).inter
      ((measurableSet_lt measurable_const ((measurable_rowMarginMass A ε).comp (measurable_savedPair P f H))).inter
      ((measurableSet_le measurable_const (Finset.measurable_prod _ (fun i _ => M i))).inter
      ((MeasurableSet.iInter fun i => measurableSet_le (M i) measurable_const).inter
      ((measurableSet_le (Finset.measurable_sum _ (fun i _ => (measurable_record_score q A Prod.fst t i).pow_const 2))
        measurable_const).inter (measurableSet_le (measurable_savedEstimate P f H s _).abs measurable_const))))))
  exact spl


omit [NeZero n] [NeZero m] in
private theorem score_tail (Q : Rule n m) (A : Fin n → Fin m → ℝ) (t : ℕ) (ht : 0<t) :
    (law (gaussianCells A)).real {ω | 1000*(t:ℝ) <
      ∑ i, (recordSum (gaussianRecord Q A Prod.fst t (atStage Q ω t)) i)^2} ≤ 1/1000 := by
  let μ := law (gaussianCells A)
  let B := {ω | 1000*(t:ℝ) < ∑ i, (recordSum (gaussianRecord Q A Prod.fst t (atStage Q ω t)) i)^2}
  have sub : B ⊆ {ω | ENNReal.ofReal (1000*(t:ℝ)) ≤ scoreEnergy Q A Prod.fst t (atStage Q ω t)} := by
    intro ω hw
    change 1000*(t:ℝ) < ∑ i, (recordSum (gaussianRecord Q A Prod.fst t (atStage Q ω t)) i)^2 at hw
    exact (ENNReal.ofReal_le_ofReal hw.le).trans_eq
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _))
  have moment := mul_meas_ge_le_lintegral (μ:=μ) ((score_meas Q A Prod.fst t).comp (measurable_atStage Q t))
    (ENNReal.ofReal (1000*(t:ℝ)))
  have H := ((mul_le_mul_left' (measure_mono (μ:=μ) sub) _).trans moment).trans_eq
    (gaussianRecord_scoreEnergy Q A Prod.fst t)
  have r := ENNReal.toReal_mono (by finiteness) H
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_natCast] at r
  change μ.real B ≤ _
  change 1000*(t:ℝ)*(μ.real B) ≤ (t:ℝ) at r
  by_contra! fail
  nlinarith [mul_pos (show 0<(t:ℝ) by exact_mod_cast ht) (sub_pos.mpr fail)]

set_option maxHeartbeats 1000000 in
/-- A heavy-side probability above 0.235 leaves more than 0.22 mass on one
measurable set of padded reference records satisfying every required bound. -/
theorem cleanRow_probability (P : Rule n m) (f : Answer n m) (hf : IsStrategy f.1 ∧ IsStrategy f.2)
    (H k : ℕ) (s : ℝ) (A : Fin n → Fin m → ℝ) (ε a b h L r δ : ℝ)
    (hs : 0<s) (hh : 0<h) (hL : 1≤L) (hr : 0≤r) (hδ : 0<δ) (hδ1 : δ≤1)
    (c2 : Real.log (2000/δ^3) ≤ r^2*s/32)
    (c3 : 7*(H+capacity s n : ℕ)/h ≤ (9/1000)*(evidenceSlope*L))
    (heavy : 47/200 < (law (gaussianCells A)).real (returnedBy P H fun y =>
      robustReport A ε a k y ∧ b<rowMarginMass A ε y)) :
    22/100 < (law (gaussianCells A)).real ((fun ω => atStage (savedRule P f H s) ω (H+capacity s n))
      ⁻¹' cleanRow P f H k s A ε a b h L r) := by
  let Q := savedRule P f H s
  let t := H+capacity s n
  let μ := law (gaussianCells A)
  let M := channelEvidenceAt Q A Prod.fst h t
  let B := {ω | (∏ i, M i ω)<exp (-L/50) ∨ ∃ i, exp (L/50)<M i ω}
  let Z := {ω | 1000*(t:ℝ) < ∑ i, (recordSum (gaussianRecord Q A Prod.fst t (atStage Q ω t)) i)^2}
  let Y := {ω | r/4 < |savedEstimate P f H s (fun i => A i 0) (atStage Q ω t)|}
  let G := (fun ω => atStage Q ω t) ⁻¹' cleanRow P f H k s A ε a b h L r
  have mB : μ.real B ≤ 9/1000 := by
    have H1 := rare_evidence_records Q A Prod.fst hh hL t
    change evidenceSlope*L*μ.real B ≤ 7*(t:ℝ)/h at H1
    have pos := mul_pos evidenceSlope_pos (show 0<L by linarith)
    exact le_of_mul_le_mul_left (H1.trans (c3.trans_eq (mul_comm _ _))) pos
  have st : 0<t := by
    change 0 < H+(⌈s⌉₊+n)
    have := NeZero.pos n
    omega
  have mZ : μ.real Z ≤ 1/1000 := score_tail Q A t st
  have mY : μ.real Y ≤ 1/1000 := by
    have H1 := padded_C2 P f hf H A (fun _ => 0) hs hr hδ c2
    dsimp only at H1
    rw [show (fun i j => A i j+(0:ℝ)) = A by funext i j; exact add_zero _] at H1
    have H2 : μ Y ≤ ENNReal.ofReal ((1/1000)*δ^3) := by
      apply le_trans (measure_mono ?_) H1
      intro ω hy
      let x := atStage Q ω t
      let y := savedEstimate P f H s (fun i => A i 0) x
      change r/4 < |y| at hy
      change r/4 < |y - ∑ i, (savedPair P f H x).1 i*0|
      simp only [mul_zero,Finset.sum_const_zero,sub_zero,hy]
    have rr := ENNReal.toReal_mono ENNReal.ofReal_ne_top H2
    rw [ENNReal.toReal_ofReal (by positivity)] at rr
    refine rr.trans ?_
    have bound := pow_le_one₀ hδ.le hδ1 (n:=3)
    linarith
  let R := returnedBy P H fun y => robustReport A ε a k y ∧ b<rowMarginMass A ε y
  have sub : R ⊆ ((G ∪ B) ∪ Z) ∪ Y := by
    intro ω w
    have ref := returnedBy_subset_saved P f H s (A:=A) (ε:=ε)
      (fun y => robustReport A ε a k y ∧ b<rowMarginMass A ε y) (fun _ hw => hw.1.1) w
    by_cases bad : ω∈Y
    · exact Or.inr bad
    left
    by_cases scores : ω∈Z
    · exact Or.inr scores
    left
    by_cases ev : ω∈B
    · exact Or.inr ev
    left
    exact ⟨ref.1,ref.2.1,ref.2.2,le_of_not_gt (fun e => ev (.inl e)),
      fun i => le_of_not_gt (fun e => ev (.inr ⟨i,e⟩)),le_of_not_gt scores,le_of_not_gt bad⟩
  have ub := measureReal_mono (μ:=μ) sub (measure_ne_top _ _)
  change 47/200 < μ.real R at heavy
  change 22/100 < μ.real G
  linarith [measureReal_union_le (μ:=μ) G B,measureReal_union_le (μ:=μ) (G∪B) Z,
    measureReal_union_le (μ:=μ) ((G∪B)∪Z) Y]
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Augmentation
