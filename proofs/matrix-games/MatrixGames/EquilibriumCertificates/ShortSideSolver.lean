import MatrixGames.EquilibriumCertificates.ShortSideStageBound
import MatrixGames.EquilibriumCertificates.IndependentRoundReadout

/-! # A constant-confidence solver independent of the longer side's logarithm -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
open MeasureTheory ProbabilityTheory Real Set ThinGames
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

def namedOutput (D : Design) (base : Rule n m) (g : Fin (trials D)) (h : Past) : Answer n m :=
  let x := summaryAt (run D base) (horizon D n m) h
  (candidate D 0 g x, anchor D m x)

attribute [local irreducible] sliceRow sliceCol empirical anchor

theorem output_m (D : Design) (base : Rule n m) (g : Fin (trials D)) : Measurable (namedOutput D base g) := by
  have p := (measurable_sliceRow (n:=n) (0:Fin m)).comp ((measurable_anchor D 0).prodMk (measurable_empirical D 0 g))
  exact (p.prodMk (measurable_anchor D m)).comp (measurable_summary ..)

theorem output_actual (D : Design) (base : Rule n m) (g : Fin (trials D)) (ω : Tape n m) :
    namedOutput D base g (atStage (run D base) ω (horizon D n m)) =
      (candidate D 0 g (actual (run D base) ω),anchor D m (actual (run D base) ω)) := by
  let Q := run D base
  let H := horizon D n m
  have eq := summary_agrees Q ω H
  have reach : epoch D n m 0 g≤H := (epoch_before_end D 0 g).trans (Nat.mul_le_mul_right _ (NeZero.pos m))
  dsimp only [namedOutput,candidate,Fin.val_zero]
  rw [anchor_congr D m eq,anchor_congr D 0 (agrees_before eq (by simp [start])),empirical_congr D 0 g (agrees_before eq reach)]

def solver (D : Design) (base : Rule n m) : Rule n m :=
  RoundReadout.policy (run D base) (horizon D n m) (namedOutput D base) (output_m D base)

theorem actual_solver_cost (D : Design) (base : Rule n m) {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) :
    expected (solver D base) E=horizon D n m :=
  RoundReadout.cost _ _ _ _ E

omit [NeZero n] in
theorem positive_horizon (D : Design) : 0<horizon D n m := by
  have tr : 0<trials D := Nat.zero_lt_succ _
  have wd : 0<width m := Fintype.card_pos
  exact Nat.mul_pos (NeZero.pos _) (Nat.add_pos_right _ (Nat.mul_pos tr wd))

omit [NeZero n] in
private theorem sum_bad_laws (D : Design) (P : Rule n m) {A : Fin n → Fin m → ℝ} {c : ℝ≥0}
    (E : CellLaws A c) (r : ℝ) (k : Fin m) :
    (∑ g : Fin (trials D),law E {ω | g∈badRounds D A r k (actual P ω)}) =
      ∫⁻ ω, ((badRounds D A r k (actual P ω)).card:ℝ≥0∞) ∂law E := by
  classical
  let G (g : Fin (trials D)) := {ω | g∈badRounds D A r k (actual P ω)}
  have mg g : MeasurableSet (G g) := (measurable_actual P) (measurable_inaccurate D A r k g)
  have eq (ω) : ((badRounds D A r k (actual P ω)).card:ℝ≥0∞)=
      ∑ g : Fin (trials D),(G g).indicator (fun _ => (1:ℝ≥0∞)) ω := by
    classical
    simp [G,Set.indicator,Finset.sum_ite]
  simp_rw [eq]
  rw [lintegral_finset_sum _ (fun g _ => measurable_const.indicator (mg g))]
  simp_rw [lintegral_indicator_const (mg _),one_mul]; rfl

theorem solver_correct {ε r : ℝ} {c : ℝ≥0} (hc : 0<c) (hr : 0<r) (accuracy : 2*((m:ℝ)+1)*r≤ε)
    (base : Rule n m) : globallyCorrect (solver (tuned n m ((c:ℝ)/r^2)) base) c ε (1/10) := by
  classical
  let D := tuned n m ((c:ℝ)/r^2)
  let Q := run D base
  let H := horizon D n m
  let T := trials D
  let P := solver D base
  intro A E
  have hp := positive_horizon (n:=n) (m:=m) D
  refine ⟨ae_of_all _ (fun ω => ⟨H,(RoundReadout.fixed_first Q H (namedOutput D base) (output_m D base) ω).1⟩),?_⟩
  let F := {ω | ∃ k : Fin m,¬stageSound A r D k (actual Q ω)}
  let G (g : Fin T) := {ω | g∈badRounds D A r (0:Fin m) (actual Q ω)}
  let B (g : Fin T) := {ω | let y:=namedOutput D base g (atStage Q ω H); ¬Good A ε y.1 y.2}
  have small (g : Fin T) : B g⊆F∪G g := by
    intro ω bad; by_contra no
    let x := actual Q ω
    have all (k : Fin m) : stageSound A r D k x := by
      by_contra nope; exact no (Or.inl ⟨k,nope⟩)
    have clean : g∉badRounds D A r (0:Fin m) x := fun h => no (Or.inr h)
    have ok := complete_slices A r (fun j => anchor D j x) (candidate D 0 g x)
      (row_strategy ..) (fun _ => anchor_strategy ..) (fun k => (all k).1)
      (fun q hq => (all 0).2 g clean q ⟨hq,fun j hj => (Nat.not_lt_zero j.val (show j.val<0 from hj)).elim⟩)
    have valid : Good A ε (candidate D 0 g x) (anchor D m x) :=
      ⟨ok.1,ok.2.1,fun i => (ok.2.2.1 i).trans accuracy,fun j => (ok.2.2.2 j).trans accuracy⟩
    apply bad
    rw [output_actual D base g ω]; exact valid
  have mpos : 0<(m:ℝ) := by exact_mod_cast NeZero.pos m
  have fc : law E F≤ENNReal.ofReal (1/50) := by
    have bound := (measure_iUnion_fintype_le (law E) (fun k : Fin m => {ω | ¬stageSound A r D k (actual Q ω)})).trans
      (Finset.sum_le_sum (fun k _ => stage_risk E hc hr base k))
    change law E {ω | ∃ k : Fin m,_}≤_
    rw [setOf_exists]
    refine bound.trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    congr 1; field_simp; ring
  have active := integral_bound E hc hr base (0:Fin m)
  have ga : (∑ g : Fin T,law E (G g)) ≤ (T:ℝ≥0∞)*ENNReal.ofReal (1/100) := by
    rw [show (∑ g : Fin T,law E (G g))=_ from sum_bad_laws D Q E r (0:Fin m)]
    refine active.trans (mul_le_mul ?_ (ENNReal.ofReal_le_ofReal ?_) (zero_le _) (zero_le _))
    · exact_mod_cast (show D.halfRounds+1≤T by dsimp [T,trials]; omega)
    · have mm : (1:ℝ)≤m := by exact_mod_cast NeZero.pos m
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [mm])
  have cost := RoundReadout.averaged_error Q H (namedOutput D base) (output_m D base) E ε hp
  change law E (error P A ε)≤_
  refine cost.trans (mul_le_mul_left' (Finset.sum_le_sum (fun g _ => (measure_mono (small g)).trans (measure_union_le _ _))) _ |>.trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ (T:ℝ≥0∞)⁻¹*((T:ℝ≥0∞)*ENNReal.ofReal (1/50)+(T:ℝ≥0∞)*ENNReal.ofReal (1/100)) :=
      mul_le_mul_left' (add_le_add (mul_le_mul_left' fc _) ga) _
    _ = ENNReal.ofReal (1/50+1/100) := by
      rw [←mul_add,←mul_assoc,ENNReal.inv_mul_cancel (by simp [T,trials]) (ENNReal.natCast_ne_top _),one_mul,
        ENNReal.ofReal_add (by norm_num) (by norm_num)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by norm_num)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
