import MatrixGames.EquilibriumCertificates.ObservableActionPlans
import MatrixGames.EquilibriumCertificates.MedianSliceUpdate

/-! # Empirical payoff records and finite sparse row schedules -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace ThinSampling
variable {n m : ℕ} [NeZero n] [NeZero m]

def samples (actions : ℕ → Cell n m) (O t : ℕ) (z : Cell n m) :=
  ∑ i : Fin t,if actions (O+i.val)=z then 1 else 0
def total (actions : ℕ → Cell n m) (observed : ℕ → ℝ) (O t : ℕ) (z : Cell n m) :=
  ∑ i : Fin t,if actions (O+i.val)=z then observed (O+i.val) else 0
def board (actions : ℕ → Cell n m) (observed : ℕ → ℝ) (O t : ℕ) (i : Fin n) (j : Fin m) :=
  total actions observed O t (i,j)/(samples actions O t (i,j):ℝ)

omit [NeZero n] [NeZero m] in
theorem measurable_board {Ω : Type*} [MeasurableSpace Ω] {σ : Ω → ℕ → Cell n m} {v : Ω → ℕ → ℝ}
    (mσ : Measurable σ) (mv : Measurable v) (O t : ℕ) : Measurable (fun x => board (σ x) (v x) O t) := by
  apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j
  apply Measurable.div
  · apply Finset.measurable_sum; intro u _; exact mv.eval.ite (mσ.eval (measurableSet_singleton _)) measurable_const
  · have mn : Measurable (fun x => samples (σ x) O t (i,j)) := Finset.measurable_sum _ fun u _ =>
        measurable_const.ite (mσ.eval (measurableSet_singleton _)) measurable_const
    exact (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp mn

omit [NeZero n] [NeZero m] in
theorem board_local {σ τ : ℕ → Cell n m} {v w : ℕ → ℝ} (O t : ℕ)
    (same : ∀ j<t,σ (O+j)=τ (O+j) ∧ v (O+j)=w (O+j)) : board σ v O t=board τ w O t := by
  funext i j; unfold board total samples
  congr 1
  · apply Finset.sum_congr rfl; intro a _; rw [(same _ a.isLt).1,(same _ a.isLt).2]
  · congr 1; apply Finset.sum_congr rfl; intro a _; rw [(same _ a.isLt).1]

def played (P : Rule n m) (ω : Tape n m) (i : ℕ) := P.cell i (atStage P ω i)
def observed (P : Rule n m) (ω : Tape n m) (i : ℕ) := ω (some (i,played P ω i))

theorem recorded_board (P : Rule n m) (ω : Tape n m) {O t h : ℕ} (le : O+t≤h) :
    board (ActionPlan.recorded P h (atStage P ω h)) (atStage P ω h).2 O t =
      board (played P ω) (observed P ω) O t := by
  apply board_local; intro j lt
  have ej : O+j<h := by omega
  exact ⟨ActionPlan.recorded_at _ _ ej,history_recorded _ _ ej⟩

omit [NeZero n] [NeZero m] in
theorem sample_count (P : Rule n m) (ω : Tape n m) (O t : ℕ) (z : Cell n m) :
    samples (played P ω) O t z=VisitConcentration.visits P O z t (atStage P ω (O+t)) := by
  unfold samples VisitConcentration.visits; apply Finset.sum_congr rfl
  intro i _; rw [stage_prefix _ _ (Nat.add_le_add_left i.isLt.le _)]; rfl

omit [NeZero n] [NeZero m] in
theorem score_sum (P : Rule n m) (ω : Tape n m) (O t : ℕ) (z : Cell n m) (v : ℝ) :
    total (played P ω) (observed P ω) O t z - samples (played P ω) O t z * v =
      VisitConcentration.centeredSum P O z v t (atStage P ω (O+t)) := by
  classical
  unfold samples total VisitConcentration.centeredSum
  push_cast; rw [Finset.sum_mul,←Finset.sum_sub_distrib]; apply Finset.sum_congr rfl
  intro i _; rw [stage_prefix _ _ (Nat.add_le_add_left i.isLt.le _)]
  change (if played P ω (O+i.val)=z then observed P ω (O+i.val) else 0) -
    _*v=if played P ω (O+i.val)=z then history P ω (O+t) (O+i.val)-v else 0
  rw [history_recorded _ _ (Nat.add_lt_add_left i.isLt _)]
  by_cases hit : P.cell (O+i.val) (atStage P ω (O+i.val))=z <;> simp [observed,played,hit]

omit [NeZero n] [NeZero m] in
theorem bad_implies_crossing (P : Rule n m) (ω : Tape n m) (O t : ℕ) (z : Cell n m) {v r : ℝ}
    (pos : 0<samples (played P ω) O t z)
    (bad : r < |board (played P ω) (observed P ω) O t z.1 z.2 - v|) :
    r*(VisitConcentration.visits P O z t (atStage P ω (O+t)):ℝ) <
      |VisitConcentration.centeredSum P O z v t (atStage P ω (O+t))| := by
  rw [←sample_count,←score_sum]
  let N := samples (played P ω) O t z
  let y := total (played P ω) (observed P ω) O t z
  change r < |y/(N:ℝ)-v| at bad
  have np : 0<(N:ℝ) := by exact_mod_cast pos
  have eq : y/(N:ℝ)-v=(y-(N:ℝ)*v)/N := by field_simp
  rw [eq,abs_div,abs_of_pos np] at bad
  exact (lt_div_iff₀ np).mp bad

omit [NeZero n] [NeZero m] in
theorem samples_mono (σ : ℕ → Cell n m) (O : ℕ) (z : Cell n m) : Monotone (fun t => samples σ O t z) := by
  apply monotone_nat_of_le_succ; intro t
  simp only [samples,Fin.sum_univ_castSucc,Fin.coe_castSucc,Fin.val_last]; omega

omit [NeZero n] [NeZero m] in
theorem samples_strict (σ : ℕ → Cell n m) (O t h u : ℕ) (z : Cell n m)
    (tu : t≤u) (uh : u<h) (hit : σ (O+u)=z) : samples σ O t z < samples σ O h z := by
  have h1 : samples σ O u z<samples σ O (u+1) z := by
    simp only [samples,Fin.sum_univ_castSucc,Fin.coe_castSucc,Fin.val_last,hit,if_true,Nat.lt_add_one]
  exact ((samples_mono σ O z tu).trans_lt h1).trans_le (samples_mono σ O z uh)

def slotRow (s : Finset (Fin n)) (u : Fin m) : Fin n :=
  if h : u.val<s.card then s.orderEmbOfFin rfl ⟨u,h⟩ else 0

omit [NeZero m] in
theorem slot_covers (s : Finset (Fin n)) (bound : s.card≤m) {i : Fin n} (hi : i∈s) :
    ∃ j : Fin m,slotRow s j=i := by
  let v := (s.orderIsoOfFin rfl).symm ⟨i,hi⟩
  refine ⟨⟨v.val,v.isLt.trans_le bound⟩,?_⟩
  rw [slotRow,dif_pos v.isLt,←Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨i,hi⟩)

omit [NeZero m] in
theorem measurable_slots {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Fin n → ℝ} (mp : Measurable p) (j : Fin m) :
    Measurable (fun x => slotRow (support (p x)) j) := by
  classical
  letI : MeasurableSpace (Finset (Fin n)) := ⊤
  have ms : Measurable (fun x => support (p x)) := by
    apply measurable_to_countable'; intro s
    have eq : (fun x => support (p x)) ⁻¹' {s}=⋂ i : Fin n,if i∈s then {x | 0<p x i} else {x | 0<p x i}ᶜ := by
      ext x; simp only [mem_preimage,mem_singleton_iff,mem_iInter]
      constructor
      · intro e i
        have ok : i∈support (p x)↔i∈s := e ▸ Iff.rfl
        simp only [support,Finset.mem_filter,Finset.mem_univ,true_and] at ok
        by_cases hi : i∈s
        · rw [if_pos hi]; exact ok.mpr hi
        · rw [if_neg hi]; exact fun pos => hi (ok.mp pos)
      · intro h; ext i
        simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
        by_cases hi : i∈s
        · simpa only [if_pos hi,mem_setOf_eq,hi,iff_true] using h i
        · simpa only [if_neg hi,mem_compl_iff,mem_setOf_eq,hi,iff_false] using h i
    rw [eq]; apply MeasurableSet.iInter; intro i
    have hv : MeasurableSet {x | 0<p x i} := measurableSet_lt measurable_const mp.eval
    split <;> first | exact hv | exact hv.compl
  exact (measurable_of_countable (fun s => slotRow s j)).comp ms

end ThinSampling
end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
