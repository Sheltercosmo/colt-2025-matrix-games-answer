import MatrixGames.EquilibriumCertificates.SparseVisitCharges

/-! # Probability of protected and active-row errors in a sparse refresh stage -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
open MeasureTheory ProbabilityTheory Real Set ThinGames VisitConcentration
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] (D : Design) (base : Rule n m)
local notation "Q" => run D base

omit [NeZero n] [NeZero m] in
private theorem measurable_count_at (P : Rule n m) (O t : ℕ) (z : Cell n m) :
    Measurable (visits P O z t) := by
  unfold visits; apply Finset.measurable_sum; intro i _
  exact measurable_const.ite (((P.cell_m _).comp (measurable_pastPrefix _)) (measurableSet_singleton z)) measurable_const

omit [NeZero n] [NeZero m] in
private theorem measurable_score_at (P : Rule n m) (O t : ℕ) (z : Cell n m) (v : ℝ) :
    Measurable (centeredSum P O z v t) := by
  unfold centeredSum; apply Finset.measurable_sum; intro i _
  exact (((measurable_pi_apply (O+i.val)).comp (measurable_snd : Measurable (Prod.snd : Past → ℕ → ℝ))).sub_const v).ite (((P.cell_m _).comp (measurable_pastPrefix _)) (measurableSet_singleton z)) measurable_const

omit [NeZero n] [NeZero m] in
theorem measurable_crossed (P : Rule n m) (A : Fin n → Fin m → ℝ) (r : ℝ) (k : Fin m) (z : Cell n m) (l : ℕ) :
    MeasurableSet (crossed D P A r k z l) := by
  let O := start D n m k
  unfold crossed; simp only [setOf_exists]
  apply MeasurableSet.iUnion; intro t
  by_cases le : t≤duration D n m
  · simp only [le,true_and]
    have ct := (measurable_count_at P O t z).comp (measurable_atStage P (O+t))
    have mv : Measurable (fun ω => (visits P O z t (atStage P ω (O+t)):ℝ)) :=
      (measurable_of_countable (fun j : ℕ => (j:ℝ))).comp ct
    exact (measurableSet_le measurable_const ct).inter (measurableSet_lt (mv.const_mul r)
      (((measurable_score_at P O t z _).comp (measurable_atStage P (O+t))).abs))
  · simp [le]

def tailRate (c r : ℝ) (l : ℕ) := ENNReal.ofReal (2*exp (-(l:ℝ)*r^2/(2*c)))

omit [NeZero n] [NeZero m] in
theorem crossed_risk (P : Rule n m) {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) (hc : 0<c)
    {r : ℝ} (hr : 0<r) (k : Fin m) (z : Cell n m) (l : ℕ) (U : Set Past) (mu : MeasurableSet U) :
    law E (((fun ω => atStage P ω (start D n m k)) ⁻¹' U)∩crossed D P A r k z l) ≤
    law E ((fun ω => atStage P ω (start D n m k)) ⁻¹' U)*tailRate c r l :=
  anytime_cell P E hc _ _ _ _ _ hr U mu

theorem expected_bad_count {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) (hc : 0<c)
    {r : ℝ} (hr : 0<r) (wu : 0<D.warmRepeats) (k : Fin m) :
    (∫⁻ ω,((badRounds D A r k (actual Q ω)).card:ℝ≥0∞) ∂law E) ≤
      (n*m:ℕ)*∑ l : Fin (duration D n m+1),if D.warmRepeats≤l.val then tailRate c r l else 0 := by
  classical
  let Evt (z : Cell n m) (l : Fin (duration D n m+1)) : Set (Tape n m) :=
    if D.warmRepeats≤l.val then crossed D Q A r k z l else ∅
  have mE (z l) : MeasurableSet (Evt z l) := by
    dsimp [Evt]; split <;> first | exact measurable_crossed .. | exact MeasurableSet.empty
  have hb (z l) : law E (Evt z l) ≤ if D.warmRepeats≤l.val then tailRate c r l else 0 := by
    by_cases ok : D.warmRepeats≤l.val
    · simpa only [Evt,if_pos ok,preimage_univ,univ_inter,measure_univ,one_mul] using crossed_risk D Q E hc hr k z l Set.univ MeasurableSet.univ
    · simp [Evt,ok]
  have path (ω) : ((badRounds D A r k (actual Q ω)).card:ℝ≥0∞) ≤
      ∑ z : Cell n m,∑ l : Fin (duration D n m+1),(Evt z l).indicator (fun _ => (1:ℝ≥0∞)) ω := by
    have nat := charge_bad D base A r wu k ω
    have cast := Nat.cast_le (α:=ℝ≥0∞).mpr nat
    push_cast at cast
    refine cast.trans_eq (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun l _ => ?_)
    by_cases ok : D.warmRepeats≤l.val <;> by_cases hit : ω∈crossed D Q A r k z l <;> simp [Evt,ok,hit,Set.indicator]
  refine (lintegral_mono path).trans ?_
  rw [lintegral_finset_sum _ (fun z _ => Finset.measurable_sum _ (fun l _ => measurable_const.indicator (mE z l)))]
  simp_rw [lintegral_finset_sum _ (fun l _ => measurable_const.indicator (mE _ l)),lintegral_indicator_const (mE _ _),one_mul]
  calc
    _ ≤ ∑ _ : Cell n m,∑ l : Fin (duration D n m+1),if D.warmRepeats≤l.val then tailRate c r l else 0 :=
      Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun l _ => hb z l
    _ = _ := by simp [Cell,nsmul_eq_mul]

omit [NeZero n] [NeZero m] in
/-- Bounding the protected rows costs the cardinality of the selected set,
even when its identity depends on the random prehistory. -/
theorem protected_risk (P : Rule n m) {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) (hc : 0<c)
    {r : ℝ} (hr : 0<r) (k : Fin m) (l R : ℕ) (S : Past → Finset (Fin n))
    (ms : ∀ i,MeasurableSet {h | i∈S h}) (bound : ∀ h,(S h).card≤R) :
    law E {ω | ∃ z : Cell n m,z.1∈S (atStage P ω (start D n m k)) ∧ ω∈crossed D P A r k z l} ≤
      (R*m:ℕ)*tailRate c r l := by
  classical
  let root := fun ω : Tape n m => atStage P ω (start D n m k)
  let U (z : Cell n m) := {h : Past | z.1∈S h}
  let sx (z : Cell n m) := root ⁻¹' U z
  have mex z : MeasurableSet (sx z) := (measurable_atStage P _) (ms z.1)
  have card (ω : Tape n m) : (∑ z : Cell n m,(sx z).indicator (fun _ => (1:ℝ≥0∞)) ω)≤(R*m:ℕ) := by
    rw [Fintype.sum_prod_type]
    have each (i : Fin n) : (∑ j : Fin m,(sx (i,j)).indicator (fun _ => (1:ℝ≥0∞)) ω)=
        if i∈S (root ω) then (m:ℝ≥0∞) else 0 := by
      by_cases inS : i∈S (root ω) <;> simp [sx,root,U,inS,Set.indicator] at *
    simp_rw [each]
    rw [Finset.sum_ite]; simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,Finset.sum_const_zero,add_zero,nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right m (bound _)
  have tot : (∑ z : Cell n m,law E (sx z)) ≤ (R*m:ℕ) := by
    have p := lintegral_mono (μ:=law E) card
    rw [lintegral_finset_sum _ (fun z _ => measurable_const.indicator (mex z))] at p
    simpa only [lintegral_indicator_const (mex _),one_mul,lintegral_const,measure_univ,mul_one] using p
  rw [setOf_exists]
  exact (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun z _ => crossed_risk D P E hc hr k z l (U z) (ms z.1))).trans
    (by rw [←Finset.sum_mul]; exact mul_le_mul_right' tot _))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
