import MatrixGames.EquilibriumCertificates.EmpiricalActionRecords

/-! # A fixed sampling schedule with adaptive sparse support refreshes -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
open MeasureTheory Set ThinGames
open scoped BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

structure Design where
  warmRepeats : ℕ
  halfRounds : ℕ

variable (D : Design)

abbrev trials := 2*D.halfRounds+1
abbrev warm (n m : ℕ) := sweepLength n m D.warmRepeats
abbrev width (m : ℕ) := Fintype.card (Fin m × Fin m)
abbrev duration (n m : ℕ) := warm D n m+trials D*width m
abbrev start (n m : ℕ) (k : ℕ) := k*duration D n m
abbrev offset (n m : ℕ) (g : ℕ) := warm D n m+g*width m
abbrev epoch (n m : ℕ) (k g : ℕ) := start D n m k+offset D n m g
abbrev horizon (n m : ℕ) := m*duration D n m
abbrev Data (n m : ℕ) := (ℕ → Cell n m) × (ℕ → ℝ)
abbrev Slot (n m : ℕ) := Fin m × ((Cell n m × Fin D.warmRepeats) ⊕ (Fin (trials D) × (Fin m × Fin m)))

def when (z : Slot D n m) : ℕ := start D n m z.1+match z.2 with
  | .inl (a,u) => (slot D.warmRepeats a u).val
  | .inr (g,p) => offset D n m g+(Fintype.equivFin (Fin m × Fin m) p).val

omit [NeZero n] [NeZero m] in
private theorem local_small (z : Slot D n m) : when D z<start D n m z.1+duration D n m := by
  rcases z with ⟨k,⟨a,u⟩|⟨g,p⟩⟩
  · have lt := (slot D.warmRepeats a u).isLt
    exact Nat.add_lt_add_left (lt.trans_le (Nat.le_add_right (warm D n m) _)) _
  · have tilt := Nat.mul_le_mul_right (width m) (show g.val+1≤trials D from g.isLt)
    rw [Nat.succ_mul] at tilt
    have lt := (Fintype.equivFin (Fin m × Fin m) p).isLt
    change _+(warm D n m+g.val*width m+_) < _+(warm D n m+trials D*width m)
    change _<width m at lt
    omega

omit [NeZero n] [NeZero m] in
theorem when_injective : Function.Injective (when D (n:=n) (m:=m)) := by
  intro z w eq
  have ord (z w : Slot D n m) (lt : z.1<w.1) : when D z<when D w := by
    have le := Nat.mul_le_mul_right (duration D n m) (show z.1.val+1≤w.1.val from lt)
    rw [Nat.succ_mul] at le
    exact (local_small D z).trans_le (le.trans (Nat.le_add_right _ _))
  have hk : z.1=w.1 := le_antisymm (le_of_not_gt (fun h => (ord w z h).ne eq.symm)) (le_of_not_gt (fun h => (ord z w h).ne eq))
  rcases z with ⟨k,z⟩; rcases w with ⟨l,w⟩; change k=l at hk; subst l
  congr 1
  have fe := Nat.add_left_cancel (show start D n m k+_=start D n m k+_ from eq)
  rcases z with ⟨a,u⟩|⟨g,p⟩ <;> rcases w with ⟨b,v⟩|⟨h,q⟩
  · exact congrArg Sum.inl ((Fintype.equivFin _).injective (Fin.ext fe))
  · exfalso; have lt := (slot D.warmRepeats a u).isLt
    change (slot D.warmRepeats a u).val=warm D n m+h.val*width m+(Fintype.equivFin _ q).val at fe
    have hh := Nat.le_add_right (warm D n m) (h.val*width m)
    exact (not_le_of_gt lt) ((hh.trans (Nat.le_add_right _ _)).trans_eq fe.symm)
  · exfalso; have lt := (slot D.warmRepeats b v).isLt
    change warm D n m+g.val*width m+(Fintype.equivFin _ p).val=(slot D.warmRepeats b v).val at fe
    have hh := Nat.le_add_right (warm D n m) (g.val*width m)
    exact (not_le_of_gt lt) ((hh.trans (Nat.le_add_right _ _)).trans_eq fe)
  · change warm D n m+g.val*width m+_=warm D n m+h.val*width m+_ at fe
    let v := Fintype.equivFin (Fin m × Fin m) p
    let w := Fintype.equivFin (Fin m × Fin m) q
    have ij : g.val*width m+v.val=h.val*width m+w.val := by dsimp [v,w]; omega
    have bound (r : Fin (width m)) (i : ℕ) : (i*width m+r.val)/width m=i := by
      have pos : 0<width m := (Nat.zero_le r.val).trans_lt r.isLt
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt r.isLt,Nat.zero_add]
    have gh : g=h := Fin.ext (by simpa only [bound] using congrArg (fun a => a/width m) ij)
    subst h
    have vq : p=q := (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel ij))
    subst q; rfl

def empirical (k g : ℕ) (x : Data n m) := board x.1 x.2 (start D n m k) (offset D n m g)

omit [NeZero n] [NeZero m] in
theorem measurable_empirical (k g : ℕ) : Measurable (empirical D (n:=n) (m:=m) k g) :=
  measurable_board measurable_fst measurable_snd _ _

private def central : (Fin (trials D) → ℝ) → Fin (trials D) :=
  (median_selector D.halfRounds id (fun i => measurable_pi_apply i)).choose

private theorem measurable_central : Measurable (central D) :=
  (median_selector D.halfRounds id (fun i => measurable_pi_apply i)).choose_spec.1

theorem central_middle (f : Fin (trials D)→ℝ) : middle D.halfRounds f (central D f) :=
  (median_selector D.halfRounds id (fun i => measurable_pi_apply i)).choose_spec.2 f

def nextAnchor (k : Fin m) (b : Fin m → ℝ) (x : Data n m) : Fin m → ℝ :=
  let col (g : Fin (trials D)) := sliceCol k b (empirical D k g x)
  col (central D (fun g => col g k))

def anchor : ℕ → Data n m → Fin m → ℝ
  | 0,_ => Pi.single 0 1
  | k+1,x => if h : k<m then nextAnchor D ⟨k,h⟩ (anchor k x) x else anchor k x

theorem anchor_strategy (k : ℕ) (x : Data n m) : IsStrategy (anchor D k x) := by
  induction k with
  | zero => exact single_mem_stdSimplex ℝ 0
  | succ k ih =>
    rw [anchor]; split
    · exact (col_member _ ih _).1
    · exact ih

attribute [local irreducible] sliceCol empirical

omit [NeZero n] [NeZero m] in
private theorem measurable_nextAnchor {Ω : Type*} [MeasurableSpace Ω] (k : Fin m) {b : Ω → Fin m → ℝ}
    {x : Ω → Data n m} (hb : Measurable b) (hx : Measurable x) : Measurable (fun w => nextAnchor D k (b w) (x w)) := by
  let Y (w : Ω) (g : Fin (trials D)) := sliceCol k (b w) (empirical D k g (x w))
  have mY (g : Fin (trials D)) : Measurable (fun w : Ω => Y w g) := by
    change Measurable ((fun z : (Fin m → ℝ) × (Fin n → Fin m → ℝ) => sliceCol k z.1 z.2) ∘
      (fun w : Ω => (b w,empirical D k g (x w))))
    apply Measurable.comp (measurable_sliceCol (n:=n) k)
    exact hb.prodMk ((measurable_empirical (n:=n) (m:=m) D k g).comp hx)
  let index (w : Ω) := central D (fun g => Y w g k)
  have mi : Measurable index := (measurable_central D).comp (measurable_pi_lambda _ fun g => (mY g).eval (a:=k))
  exact (measurable_from_prod_countable (f:=fun p : Ω × Fin (trials D) => Y p.1 p.2) mY).comp (measurable_id.prodMk mi)

omit [NeZero n] in
theorem measurable_anchor (k : ℕ) : Measurable (anchor D (n:=n) (m:=m) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    by_cases hk : k<m
    · change Measurable (fun x => if h : k<m then nextAnchor D ⟨k,h⟩ (anchor D k x) x else anchor D k x)
      simp only [dif_pos hk]
      exact measurable_nextAnchor D ⟨k,hk⟩ ih measurable_id
    · simpa only [anchor,dif_neg hk] using ih

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
