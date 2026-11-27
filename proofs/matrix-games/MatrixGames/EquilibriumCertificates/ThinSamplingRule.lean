import MatrixGames.EquilibriumCertificates.ThinSamplingSchedule

/-! # Serializing the sparse empirical saddle algorithm on one observation tape -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
open MeasureTheory Set ThinGames
open scoped BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] (D : Design)

def agrees (t : ℕ) (x y : Data n m) := ∀ j<t,x.1 j=y.1 j ∧ x.2 j=y.2 j

omit [NeZero n] [NeZero m] in
theorem agrees_before {t h : ℕ} {x y : Data n m} (eq : agrees h x y) (le : t≤h) : agrees t x y :=
  fun j lt => eq j (lt.trans_le le)

omit [NeZero n] [NeZero m] in
theorem empirical_congr (k g : ℕ) {x y : Data n m} (eq : agrees (epoch D n m k g) x y) :
    empirical D k g x=empirical D k g y :=
  board_local _ _ (fun _ lt => eq _ (Nat.add_lt_add_left lt _))

omit [NeZero n] [NeZero m] in
theorem epoch_before_end (k : ℕ) (g : Fin (trials D)) : epoch D n m k g≤start D n m (k+1) := by
  have le := Nat.mul_le_mul_right (width m) g.isLt.le
  change k*_+(warm D n m+g.val*width m)≤(k+1)*_
  rw [Nat.succ_mul]; exact Nat.add_le_add_left (Nat.add_le_add_left le _) _

omit [NeZero n] in
theorem anchor_congr (k : ℕ) {x y : Data n m} (eq : agrees (start D n m k) x y) :
    anchor D k x=anchor D k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev := ih (agrees_before eq (Nat.mul_le_mul_right _ (Nat.le_succ k)))
    by_cases hk : k<m
    · have all (g : Fin (trials D)) : sliceCol ⟨k,hk⟩ (anchor D k x) (empirical D k g x) =
          sliceCol ⟨k,hk⟩ (anchor D k y) (empirical D k g y) := by
        rw [prev,empirical_congr D k g (agrees_before eq (epoch_before_end D k g))]
      simp only [anchor,dif_pos hk,nextAnchor]
      simp_rw [all]
    · simpa only [anchor,dif_neg hk] using prev

def scheduled (z : Slot D n m) (x : Data n m) : Cell n m :=
  match z.2 with
  | .inl (a,_) => a
  | .inr (g,u,j) => (slotRow (support (sliceRow z.1 (anchor D z.1 x) (empirical D z.1 g x))) u,j)

attribute [local irreducible] sliceRow empirical anchor

theorem measurable_scheduled (z : Slot D n m) : Measurable (scheduled D z) := by
  rcases z with ⟨k,⟨a,u⟩|⟨g,u,j⟩⟩
  · exact measurable_const
  · apply Measurable.prodMk _ measurable_const
    apply measurable_slots
    exact (measurable_sliceRow k).comp ((measurable_anchor D k).prodMk (measurable_empirical D k g))

theorem scheduled_congr (z : Slot D n m) {x y : Data n m} (eq : agrees (when D z) x y) :
    scheduled D z x=scheduled D z y := by
  rcases z with ⟨k,⟨a,u⟩|⟨g,u,j⟩⟩
  · rfl
  · have since : start D n m k ≤ when D (n:=n) (k,Sum.inr (g,u,j)) := Nat.le_add_right _ _
    have before : epoch D n m k g ≤ when D (n:=n) (k,Sum.inr (g,u,j)) := by
      exact Nat.add_le_add_left (Nat.le_add_right (offset D n m g) _) (start D n m k)
    simp only [scheduled,anchor_congr D k (agrees_before eq since),empirical_congr D k g (agrees_before eq before)]

def slotPlan : ActionPlan n m where
  next t σ h := if e : ∃ z : Slot D n m,when D z=t then scheduled D e.choose (σ,h.2) else (0,0)
  next_m t := by
    classical
    by_cases e : ∃ z : Slot D n m,when D z=t
    · simp only [Function.uncurry,dif_pos e]
      exact (measurable_scheduled D e.choose).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    · simp only [Function.uncurry,dif_neg e]; exact measurable_const

def run (base : Rule n m) := ActionPlan.compile (slotPlan D) base
def actual (P : Rule n m) (ω : Tape n m) : Data n m := (played P ω,observed P ω)

theorem played_slot (base : Rule n m) (ω : Tape n m) (z : Slot D n m) :
    played (run D base) ω (when D z)=scheduled D z (actual (run D base) ω) := by
  classical
  let Q := run D base
  let t := when D z
  let h := atStage Q ω t
  let before : Data n m := (ActionPlan.recorded Q t h,h.2)
  have hit : ∃ u : Slot D n m,when D u=t := ⟨z,rfl⟩
  have hz : hit.choose=z := when_injective D hit.choose_spec
  have eq : agrees t before (actual Q ω) :=
    fun j hj => ⟨ActionPlan.recorded_at _ _ hj,history_recorded _ _ hj⟩
  change (ActionPlan.compile (slotPlan D) base).cell t h=_
  rw [ActionPlan.compile_cell]
  simp only [slotPlan,dif_pos hit,hz]
  exact scheduled_congr D z eq

omit [NeZero n] [NeZero m] in
theorem measurable_actual (P : Rule n m) : Measurable (actual P) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda; intro i; exact (P.cell_m _).comp (measurable_atStage _ _)
  · apply measurable_pi_lambda; intro i
    let f (ω : Tape n m) (a : Cell n m) := ω (some (i,a))
    have mf := measurable_from_prod_countable (f:=fun z : Tape n m × Cell n m => f z.1 z.2) (fun a => (measurable_pi_apply (some (i,a)) : Measurable (fun ω : Tape n m => ω (some (i,a)))))
    exact mf.comp (measurable_id.prodMk ((P.cell_m _).comp (measurable_atStage _ _)))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
