import MatrixGames.EquilibriumCertificates.SparseSliceCertificate
import Mathlib.Topology.GDelta.UniformSpace

/-! # Borel selection of protected row constraints on an observed slice -/
namespace GameUniqueness.EquilibriumCertificates.ThinGames
open Set MeasureTheory
open scoped BigOperators
noncomputable section
variable {n m : ℕ}

theorem measurable_restrictedBoard (k : Fin m) : Measurable (fun x : (Fin m → ℝ) × (Fin n → Fin m → ℝ) =>
    restrictedBoard k x.1 x.2) := by
  apply measurable_pi_lambda; intro i
  apply measurable_pi_lambda; intro j
  unfold restrictedBoard rowPay vertex
  apply Finset.measurable_sum; intro l _
  apply Measurable.mul (measurable_snd.eval.eval)
  split <;> try exact measurable_fst.eval
  split <;> try exact measurable_const
  unfold remainder; apply Finset.measurable_sum; intro r _
  split <;> first | exact measurable_fst.eval | exact measurable_const

theorem measurable_sliceValue (k : Fin m) :
    Measurable (fun x : (Fin m → ℝ) × (Fin n → Fin m → ℝ) => sliceValue k x.1 x.2) :=
  Selector.measurable_v.comp (measurable_restrictedBoard _)

theorem measurable_sliceRow (k : Fin m) :
    Measurable (fun x : (Fin m → ℝ) × (Fin n → Fin m → ℝ) => sliceRow k x.1 x.2) :=
  Selector.measurable_p.comp (measurable_restrictedBoard _)

theorem measurable_sliceCol (k : Fin m) :
    Measurable (fun x : (Fin m → ℝ) × (Fin n → Fin m → ℝ) => sliceCol k x.1 x.2) := by
  apply measurable_pi_lambda; intro j
  unfold sliceCol mixture
  apply Finset.measurable_sum; intro i _
  apply Measurable.mul ((Selector.measurable_q.comp (measurable_restrictedBoard k)).eval)
  unfold vertex; split <;> try exact measurable_fst.eval
  split <;> try exact measurable_const
  unfold remainder; apply Finset.measurable_sum; intro r _
  split <;> first | exact measurable_fst.eval | exact measurable_const

def controls (k : Fin m) (A : Fin n → Fin m → ℝ) (s : Finset (Fin n)) (b : Fin m → ℝ) (v : ℝ) :=
  ∀ q∈slice k b,(∀ i∈s,rowPay A q i≤v) → ∃ y∈feasible (slice k b) A v,y k=q k

private abbrev Param (m : ℕ) := (Fin m → ℝ) × ℝ
private abbrev Simplex (m : ℕ) := ↥(stdSimplex ℝ (Fin m))

/-- A projection counterexample is an existential quantifier over a compact
simplex, with a closed feasibility condition and an open non-completion
condition. Its parameter set is a countable union of closed sets. -/
theorem measurable_controls (k : Fin m) (A : Fin n → Fin m → ℝ) (s : Finset (Fin n)) :
    MeasurableSet {x : Param m | controls k A s x.1 x.2} := by
  classical
  letI : CompactSpace (Simplex m) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex _)
  let reduced := {z : Param m × Simplex m | (∀ j<k,z.2.val j=z.1.1 j) ∧ ∀ i∈s,rowPay A z.2.val i≤z.1.2}
  have cp : IsClosed reduced := by
    simp only [reduced,setOf_and,setOf_forall]
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)) (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (continuous_finset_sum _ fun j _ => continuous_const.mul ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))) (by fun_prop))
  let total := {z : (Param m × Simplex m) × Simplex m |
    (∀ j<k,z.2.val j=z.1.1.1 j) ∧ (∀ i,rowPay A z.2.val i≤z.1.1.2) ∧ z.2.val k=z.1.2.val k}
  have ct : IsClosed total := by
    simp only [total,setOf_and,setOf_forall]
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)) (by fun_prop)).inter
      ((isClosed_iInter fun _ => isClosed_le (continuous_finset_sum _ fun j _ => continuous_const.mul ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))) (by fun_prop)).inter (isClosed_eq ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)) ((continuous_apply k).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))
  let K := Prod.fst '' total
  have ck : IsClosed K := isClosedMap_fst_of_compactSpace _ ct
  obtain ⟨O,mo,eq⟩ := ck.isGδ.eq_iInter_nat
  have ident : {x : Param m | controls k A s x.1 x.2}ᶜ=Prod.fst '' (reduced∩Kᶜ) := by
    ext x; constructor
    · intro h; change ¬controls k A s x.1 x.2 at h
      unfold controls at h; push_neg at h
      obtain ⟨q,qf,qc,no⟩ := h
      refine ⟨⟨x,⟨q,qf.1⟩⟩,⟨⟨qf.2,qc⟩,?_⟩,rfl⟩
      rintro ⟨⟨z,y⟩,⟨fy,vy,ey⟩,e⟩
      change z=(x,⟨q,qf.1⟩) at e
      subst z
      exact no y.val ⟨⟨y.property,fy⟩,vy⟩ ey
    · rintro ⟨⟨z,q⟩,⟨⟨fq,qr⟩,no⟩,rfl⟩ ok
      obtain ⟨y,⟨fy,vy⟩,eq⟩ := ok q.val ⟨q.property,fq⟩ qr
      exact no ⟨((z,q),⟨y,fy.1⟩),⟨fy.2,vy,eq⟩,rfl⟩
  apply MeasurableSet.of_compl
  rw [ident,eq,compl_iInter,inter_iUnion,image_iUnion]
  exact MeasurableSet.iUnion fun j => (isClosedMap_fst_of_compactSpace _ (cp.inter (mo j).isClosed_compl)).measurableSet

/-- Select one eligible family of projection witnesses by enumerating
finitely many subsets. Membership of every labeled row is measurable. -/
theorem projection_witness_selector [NeZero n] (k : Fin m) (A : Fin n → Fin m → ℝ) {a : ℝ} (ha : 0≤a) :
    ∃ W : (Fin m → ℝ) → Finset (Fin n),
      (∀ i,MeasurableSet {b | i∈W b}) ∧
      ∀ b,IsStrategy b → (W b).card≤2*(m+1) ∧ controls k A (W b) b (sliceValue k b A+2*a) := by
  classical
  let v b := sliceValue k b A+2*a
  have mv : Measurable v := ((measurable_sliceValue k).comp (measurable_id.prodMk measurable_const)).add_const _
  let pred (s : Finset (Fin n)) (b : Fin m → ℝ) := s.card≤2*(m+1) ∧ controls k A s b (v b)
  have mp (s) : MeasurableSet (pred s) :=
    (MeasurableSet.const _).inter ((measurable_id.prodMk mv) (measurable_controls k A s))
  let choose (ls : List (Finset (Fin n))) (b : Fin m → ℝ) := ls.foldr (fun s r => if pred s b then s else r) ∅
  have mc (ls) (i : Fin n) : MeasurableSet {b | i∈choose ls b} := by
    induction ls with
    | nil => simp [choose]
    | cons s ls ih =>
      change MeasurableSet {b | i∈if pred s b then s else choose ls b}
      by_cases hi : i∈s
      · have eq : {b | i∈if pred s b then s else choose ls b}=({b | pred s b})∪{b | i∈choose ls b} := by
          ext b; by_cases p : pred s b <;> simp [p,hi]
        rw [eq]; exact (mp _).union ih
      · have eq : {b | i∈if pred s b then s else choose ls b}=({b | pred s b})ᶜ∩{b | i∈choose ls b} := by
          ext b; by_cases p : pred s b <;> simp [p,hi]
        rw [eq]; exact (mp _).compl.inter ih
  have sat (ls) (b) (h : ∃ s∈ls,pred s b) : pred (choose ls b) b := by
    induction ls with
    | nil => simp at h
    | cons s ls ih =>
      by_cases p : pred s b
      · simpa only [choose,List.foldr_cons,if_pos p] using p
      · simpa only [choose,List.foldr_cons,if_neg p] using ih (by
          obtain ⟨t,ht,pt⟩ := h; exact ⟨t,(List.mem_cons.mp ht).resolve_left (fun eq => p (eq ▸ pt)),pt⟩)
  let all := (Finset.univ : Finset (Finset (Fin n))).toList
  refine ⟨choose all,mc all,fun b hb => sat all b ?_⟩
  haveI : NeZero m := ⟨fun e => by have := k.isLt; omega⟩
  have ne : (feasible (slice k b) A (v b)).Nonempty :=
    ⟨sliceCol k b A,col_member k hb A,fun i => (col_upper k b A i).trans (by dsimp [v]; linarith)⟩
  obtain ⟨s,sz,ok⟩ := projection_witnesses (convex_slice k b) (compact_slice k b) A (v b) ne k
  exact ⟨s,by simp [all],sz,ok⟩

/-- The entire small protected family can be conditioned on the incoming
history. Its membership tests are Borel in the observed slice anchor. -/
theorem measurable_protected_rows [NeZero n] [NeZero m] (k : Fin m) (A : Fin n → Fin m → ℝ) {a : ℝ} (ha : 0≤a) :
    ∃ S : (Fin m → ℝ) → Finset (Fin n), (∀ i,MeasurableSet {b | i∈S b}) ∧
      ∀ b,IsStrategy b → (S b).card≤3*(m+1) ∧ ∀ B : Fin n → Fin m → ℝ,
        (∀ i∈S b,∀ j,|A i j-B i j|≤a) → (∀ i∈support (sliceRow k b B),∀ j,|A i j-B i j|≤a) →
        (∀ q∈slice k b,sliceValue k b A-2*a≤baseline A (sliceRow k b B) q) ∧
        (∃ y∈feasible (slice k b) A (sliceValue k b A+2*a),y k=sliceCol k b B k) := by
  classical
  obtain ⟨W,mW,hw⟩ := projection_witness_selector k A ha
  refine ⟨fun b => W b ∪ support (sliceRow k b A),fun i => ?_,fun b hb => ?_⟩
  · have m : Measurable (fun b => sliceRow k b A i) :=
      ((measurable_sliceRow k).comp (measurable_id.prodMk measurable_const)).eval
    simpa only [Finset.mem_union,support,Finset.mem_filter,Finset.mem_univ,true_and] using
      (mW i).union (measurableSet_lt measurable_const m)
  · have hw' := (hw b hb).1
    have hs := row_sparse k b A
    exact ⟨(Finset.card_union_le ..).trans (by omega),step_of_witness k hb A _ (hw b hb).2⟩

end
end GameUniqueness.EquilibriumCertificates.ThinGames
