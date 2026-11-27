import MatrixGames.EquilibriumCertificates.FiniteExperimentBellman

/-! # The finite-prior recursion for direct errors and query counts

The output space may be infinite. A fixed finite list of environments
attributes to each output a finite set of environments where it succeeds.
Every such profile has a representative in the original output space.
The two price vectors charge queries and errors separately. At the horizon
an unresolved run abstains without reporting an incorrect answer. -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open Finset
open scoped BigOperators
noncomputable section
variable {I Q Y O : Type*} [Fintype I] [Fintype Q] [Fintype Y] [Nonempty O]

def signature (good : I → O → Prop) (o : O) : Finset I := by
  classical
  exact univ.filter fun i => good i o

def Profile (good : I → O → Prop) := Set.range (signature good)
instance profileFinite (good : I → O → Prop) : Finite (Profile good) := Subtype.finite
instance profileFintype (good : I → O → Prop) : Fintype (Profile good) := Fintype.ofFinite _
instance profileNonempty (good : I → O → Prop) : Nonempty (Profile good) := by
  obtain ⟨o⟩ := ‹Nonempty O›
  exact ⟨⟨signature good o,o,rfl⟩⟩

def representative (good : I → O → Prop) (s : Profile good) : O := Classical.choose s.2

omit [Nonempty O] in
theorem mem_iff_success (good : I → O → Prop) (s : Profile good) (i : I) [DecidableEq I] :
    i∈s.val ↔ good i (representative good s) := by
  have eq : signature good (representative good s)=s.val := Classical.choose_spec s.2
  rw [←eq]
  simp [signature]

def priorExperiment (obs : I → Q → Lottery Y) (good : I → O → Prop) :
    Experiment (I⊕I) Q Y (Profile good) Unit := by
  classical
  exact {
    observation := fun i q => (Sum.elim obs obs i q : Lottery Y)
    queryCharge := fun i _ => i.elim (fun _ => 1) (fun _ => 0)
    reportCharge := fun i z => i.elim (fun _ => 0) (fun j => if j∈z.val then 0 else 1)
    finalCharge := fun _ _ => 0 }

def priorValue (obs : I → Q → Lottery Y) (good : I → O → Prop)
    (k : ℕ) (c e : I → ℝ) :=
  bellman (priorExperiment obs good) k (Sum.elim c e)

def miss (s : Finset I) (e : I → ℝ) := by
  classical
  exact ∑ i, if i∈s then 0 else e i

def greatestReward (good : I → O → Prop) (e : I → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun s : Profile good => ∑ i∈s.val, e i

omit [Nonempty O] in
private theorem miss_eq (s : Finset I) (e : I→ℝ) :
    miss s e=(∑ i,e i)-(∑ i∈s,e i) := by
  classical
  apply eq_sub_iff_add_eq.mpr
  unfold miss
  have eq : (∑ i∈s,e i)=∑ i, if i∈s then e i else 0 := by rw [sum_ite_mem,univ_inter]
  rw [eq,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i∈s <;> simp [h]

theorem least_report (good : I → O → Prop) (e : I → ℝ) :
    least (fun s : Profile good => miss s.val e) = (∑ i,e i)-greatestReward good e := by
  classical
  obtain ⟨a,_,ha⟩ := exists_mem_eq_inf' univ_nonempty (fun s : Profile good => miss s.val e)
  obtain ⟨b,_,hb⟩ := exists_mem_eq_sup' univ_nonempty (fun s : Profile good => ∑ i∈s.val,e i)
  apply le_antisymm
  · refine (inf'_le _ (mem_univ b)).trans_eq ?_
    exact (miss_eq b.val e).trans (congrArg (_-·) hb.symm)
  · rw [least,ha,miss_eq]
    exact sub_le_sub_left (le_sup' _ (mem_univ a)) _

/-- The maximum reward is precisely that of the largest-weight subset whose
success sets share an actual output, even for an infinite output space. -/
theorem greatest_compatible_reward (good : I → O → Prop) (e : I → ℝ)
    (nonneg : ∀ i,0≤e i) :
    IsGreatest {v : ℝ | ∃ (s : Finset I) (o : O), (∀ i∈s,good i o) ∧ v=∑ i∈s,e i}
      (greatestReward good e) := by
  classical
  obtain ⟨s,_,hs⟩ := exists_mem_eq_sup' univ_nonempty (fun s : Profile good => ∑ i∈s.val,e i)
  refine ⟨⟨s.val,representative good s,fun i h => (mem_iff_success good s i).mp h,hs⟩,?_⟩
  rintro v ⟨u,o,h,rfl⟩
  let p : Profile good := ⟨signature good o,o,rfl⟩
  have subset : u⊆p.val := by intro i hi; simpa [p,signature] using h i hi
  exact (sum_le_sum_of_subset_of_nonneg subset (fun i _ _ => nonneg i)).trans (le_sup' (fun s : Profile good => ∑ i∈s.val,e i) (mem_univ p))

omit [Fintype Q] [Nonempty O] in
private theorem price_report (good : I → O → Prop) (obs : I → Q → Lottery Y) (c e : I→ℝ)
    (s : Profile good) :
    price (Sum.elim c e) (fun i => (priorExperiment obs good).reportCharge i s)=miss s.val e := by
  classical
  simp [price,priorExperiment,Fintype.sum_sum_type, miss]

omit [Fintype Q] [Nonempty O] in
private theorem price_query (good : I → O → Prop) (obs : I → Q → Lottery Y) (c e : I→ℝ) (q : Q) :
    price (Sum.elim c e) (fun i => (priorExperiment obs good).queryCharge i q)=∑ i,c i := by
  simp [price,priorExperiment,Fintype.sum_sum_type]

omit [Fintype Q] [Nonempty O] in
private theorem updated (good : I → O → Prop) (obs : I → Q → Lottery Y)
    (c e : I→ℝ) (q : Q) (y : Y) :
    update (priorExperiment obs good) (Sum.elim c e) q y =
      Sum.elim (fun i => c i * (obs i q).mass y) (fun i => e i * (obs i q).mass y) := by
  funext i
  cases i <;> rfl

theorem least_sum {S T : Type*} [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
    (f : S⊕T → ℝ) :
    least f=min (least fun x => f (.inl x)) (least fun y => f (.inr y)) := by
  obtain ⟨a,_,ha⟩ := exists_mem_eq_inf' univ_nonempty (fun x => f (.inl x))
  obtain ⟨b,_,hb⟩ := exists_mem_eq_inf' univ_nonempty (fun y => f (.inr y))
  apply le_antisymm
  · apply le_min
    · exact (inf'_le f (mem_univ (.inl a))).trans_eq ha.symm
    · exact (inf'_le f (mem_univ (.inr b))).trans_eq hb.symm
  · obtain ⟨s,_,hs⟩ := exists_mem_eq_inf' univ_nonempty f
    rw [show least f=f s from hs]
    cases s with
    | inl a => exact min_le_of_left_le (inf'_le _ (mem_univ a))
    | inr b => exact min_le_of_right_le (inf'_le _ (mem_univ b))

theorem priorValue_zero (obs : I → Q → Lottery Y) (good : I → O → Prop) (c e : I→ℝ) :
    priorValue obs good 0 c e=0 := by
  simp [priorValue,bellman,least,price,priorExperiment]

theorem priorValue_succ [Nonempty Q] (obs : I → Q → Lottery Y) (good : I → O → Prop)
    (k : ℕ) (c e : I → ℝ) :
    priorValue obs good (k+1) c e =
      min ((∑ i, e i)-greatestReward good e)
        ((∑ i,c i) + least fun q => ∑ y, priorValue obs good k
          (fun i => c i*(obs i q).mass y) (fun i => e i*(obs i q).mass y)) := by
  unfold priorValue
  rw [bellman,least_sum]
  congr 1
  · simp only [decisionValue,price_report,least_report]
  · simp only [decisionValue,price_query,updated]
    let v := fun q => ∑ y, bellman (priorExperiment obs good) k
      (Sum.elim (fun i => c i*(obs i q).mass y) (fun i => e i*(obs i q).mass y))
    obtain ⟨q,_,hq⟩ := exists_mem_eq_inf' univ_nonempty v
    obtain ⟨r,_,hr⟩ := exists_mem_eq_inf' univ_nonempty (fun q => (∑ i,c i)+v q)
    change least (fun q => (∑ i,c i)+v q)=(∑ i,c i)+least v
    apply le_antisymm
    · exact (inf'_le _ (mem_univ q)).trans_eq (congrArg (_+·) hq.symm)
    · rw [show least (fun q => (∑ i,c i)+v q)=(∑ i,c i)+v r from hr]
      exact add_le_add_left (inf'_le _ (mem_univ r)) _

/-- In the first copy of an environment the cumulative charge is the actual
number of queries in expectation. In its second copy it is the probability
of a direct invalid report. Only the report's success profile is needed. -/
theorem priorValue_isLeast (obs : I → Q → Lottery Y) (good : I → O → Prop)
    (k : ℕ) (c e : I → ℝ) :
    IsLeast (Set.range fun P : Policy Q Y (Profile good) Unit k =>
      (∑ i, c i * charge (priorExperiment obs good) P (.inl i))+
      (∑ i, e i * charge (priorExperiment obs good) P (.inr i)))
      (priorValue obs good k c e) := by
  simpa only [price,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,priorValue]
    using bellman_isLeast (priorExperiment obs good) k (Sum.elim c e)

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
