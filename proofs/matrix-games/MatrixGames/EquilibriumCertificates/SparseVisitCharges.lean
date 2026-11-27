import MatrixGames.EquilibriumCertificates.ThinSamplingRule

/-! # Charging inaccurate active rows to distinct visits of their cells -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
open MeasureTheory Set ThinGames
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] (D : Design) (base : Rule n m)
local notation "Q" => run D base

theorem warm_samples (ω : Tape n m) (k : Fin m) (z : Cell n m) :
    samples (played Q ω) (start D n m k) (warm D n m) z=D.warmRepeats := by
  classical
  unfold samples
  rw [←Equiv.sum_comp (Fintype.equivFin (Cell n m × Fin D.warmRepeats))]
  have hit (p : Cell n m × Fin D.warmRepeats) :
      played Q ω (start D n m k+(Fintype.equivFin _ p).val)=p.1 := played_slot D base ω (k,Sum.inl p)
  simp_rw [hit]; rw [Fintype.sum_prod_type]
  have each (x : Cell n m) : (∑ _ : Fin D.warmRepeats,if x=z then (1:ℕ) else 0)=if x=z then D.warmRepeats else 0 := by
    by_cases h : x=z <;> simp [h]
  simp_rw [each]; simp

theorem populated (ω : Tape n m) (k : Fin m) (g : Fin (trials D)) (z : Cell n m) :
    D.warmRepeats≤samples (played Q ω) (start D n m k) (offset D n m g) z :=
  (warm_samples D base ω k z).symm.le.trans (samples_mono _ _ _ (Nat.le_add_right _ _))

abbrev candidate (D : Design) (k : Fin m) (g : Fin (trials D)) (x : Data n m) :=
  sliceRow k (anchor D k x) (empirical D k g x)

theorem active_gains_visit (ω : Tape n m) (k : Fin m) (g t : Fin (trials D)) (lt : g<t) (z : Cell n m)
    (active : z.1∈support (candidate D k g (actual Q ω))) :
    samples (played Q ω) (start D n m k) (offset D n m g) z <
      samples (played Q ω) (start D n m k) (offset D n m t) z := by
  obtain ⟨l,eq⟩ := slot_covers _ (row_sparse k _ _) active
  let j := (Fintype.equivFin (Fin m × Fin m) (l,z.2)).val
  have jt : j<width m := (Fintype.equivFin _ (l,z.2)).isLt
  have hit := played_slot D base ω (k,Sum.inr (g,l,z.2))
  change played Q ω (start D n m k+(offset D n m g+j))=(slotRow (support (candidate D k g (actual Q ω))) l,z.2) at hit
  rw [eq] at hit
  apply samples_strict _ _ _ _ (offset D n m g+j) _ (Nat.le_add_right _ _) _ hit
  have le := Nat.mul_le_mul_right (width m) (show g.val+1≤t.val from lt)
  rw [Nat.succ_mul] at le
  change warm D n m+g.val*width m+j < warm D n m+t.val*width m
  omega

def badRounds (A : Fin n → Fin m → ℝ) (r : ℝ) (k : Fin m) (x : Data n m) : Finset (Fin (trials D)) := by
  classical
  exact Finset.univ.filter fun g => ∃ z : Cell n m, z.1∈support (candidate D k g x) ∧ r < |empirical D k g x z.1 z.2-A z.1 z.2|

omit [NeZero n] in
theorem measurable_inaccurate (A : Fin n → Fin m → ℝ) (r : ℝ) (k : Fin m) (g : Fin (trials D)) :
    MeasurableSet {x : Data n m | g∈badRounds D A r k x} := by
  classical
  have pc : Measurable (candidate D (n:=n) k g) :=
    (measurable_sliceRow (n:=n) k).comp ((measurable_anchor D k).prodMk (measurable_empirical D k g))
  simp only [badRounds,support,Finset.mem_filter,Finset.mem_univ,true_and,setOf_exists]
  exact MeasurableSet.iUnion fun z => (measurableSet_lt measurable_const (pc.eval (a:=z.1))).inter
    (measurableSet_lt measurable_const (((measurable_empirical D k g).eval (a:=z.1) |>.eval (a:=z.2)).sub_const _).abs)

omit [NeZero n] in
theorem measurable_bad_count (A : Fin n → Fin m → ℝ) (r : ℝ) (k : Fin m) :
    Measurable (fun x : Data n m => (badRounds D A r k x).card) := by
  classical
  have eq (x : Data n m) : (badRounds D A r k x).card=∑ g : Fin (trials D),if g∈badRounds D A r k x then 1 else 0 := by
    simp [Finset.sum_ite]
  simp_rw [eq]; exact Finset.measurable_sum _ fun g _ => measurable_const.ite (measurable_inaccurate D _ _ _ g) measurable_const

def crossed (P : Rule n m) (A : Fin n → Fin m → ℝ) (r : ℝ) (k : Fin m) (z : Cell n m) (l : ℕ) : Set (Tape n m) :=
  {ω | ∃ t≤duration D n m, let h:=atStage P ω (start D n m k+t)
    l≤VisitConcentration.visits P (start D n m k) z t h ∧
    r*(VisitConcentration.visits P (start D n m k) z t h:ℝ) < |VisitConcentration.centeredSum P (start D n m k) z (A z.1 z.2) t h|}

omit [NeZero n] [NeZero m] in
theorem samples_le (σ : ℕ → Cell n m) (O t : ℕ) (z : Cell n m) : samples σ O t z≤t := by
  unfold samples
  calc
    _ ≤ ∑ i : Fin t,1 := Finset.sum_le_sum fun i _ => by split <;> decide
    _ = _ := by simp

/-- A bad round carries the label of one inaccurate active cell and its
current count. Updating every active cell makes those labels distinct. -/
theorem charge_bad (A : Fin n → Fin m → ℝ) (r : ℝ) (wa : 0<D.warmRepeats) (k : Fin m) (ω : Tape n m) :
    (badRounds D A r k (actual Q ω)).card ≤
      ∑ z : Cell n m,∑ l : Fin (duration D n m+1),if D.warmRepeats≤l.val ∧ ω∈crossed D Q A r k z l then 1 else 0 := by
  classical
  let T := duration D n m
  let O := start D n m k
  let bad := badRounds D A r k (actual Q ω)
  have pick (g : bad) : ∃ z : Cell n m,z.1∈support (candidate D k g.val (actual Q ω)) ∧
      r < |empirical D k g.val (actual Q ω) z.1 z.2-A z.1 z.2| := (Finset.mem_filter.mp g.property).2
  let z (g : bad) := (pick g).choose
  let t (g : bad) := offset D n m g.val
  have cap (g : bad) : t g≤T := Nat.add_le_add_left (Nat.mul_le_mul_right _ g.val.isLt.le) _
  let l (g : bad) := samples (played Q ω) O (t g) (z g)
  have vl (g : bad) : l g<T+1 := Nat.lt_succ_of_le ((samples_le _ _ _ _).trans (cap g))
  let f (g : bad) : Cell n m × Fin (T+1) := (z g,⟨l g,vl g⟩)
  let eligible := Finset.univ.filter fun u : Cell n m × Fin (T+1) => D.warmRepeats≤u.2.val ∧ ω∈crossed D Q A r k u.1 u.2
  have incl (g : bad) : f g∈eligible := by
    have w := populated D base ω k g.val (z g)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,t g,cap g,?_,?_⟩
    · exact (sample_count ..).le
    · exact bad_implies_crossing Q ω O (t g) (z g) (wa.trans_le w) (pick g).choose_spec.2
  have inj : Function.Injective f := by
    intro i j eq
    have zz : z i=z j := congrArg Prod.fst eq
    have ll : l i=l j := congrArg (fun u : Cell n m × Fin (T+1) => u.2.val) eq
    have no (i j : bad) (lt : i.val<j.val) (ee : z i=z j) : l i<l j := by
      have up := active_gains_visit D base ω k i.val j.val lt (z i) (pick i).choose_spec.1
      change _<samples (played Q ω) O (t j) (z j)
      rw [←ee]; exact up
    apply Subtype.ext
    exact le_antisymm (le_of_not_gt (fun lt => (no j i lt zz.symm).ne ll.symm)) (le_of_not_gt (fun lt => (no i j lt zz).ne ll))
  have card := Fintype.card_le_of_injective (fun g : bad => (⟨f g,incl g⟩ : eligible)) (fun i j h => inj (congrArg Subtype.val h))
  rw [Fintype.card_coe,Fintype.card_coe] at card
  rw [Finset.card_filter,Fintype.sum_prod_type] at card
  exact card

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
