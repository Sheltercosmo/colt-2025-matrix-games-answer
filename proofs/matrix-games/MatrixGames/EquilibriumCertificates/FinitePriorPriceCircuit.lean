import MatrixGames.EquilibriumCertificates.PointwisePriorRecursion
import MatrixGames.EquilibriumCertificates.EquilibriumRegretCircuit

/-! # An arithmetic circuit for a finite-list Bellman price

The inputs give cell probabilities, prior masses, and a zero-one test for
each finite intersection of acceptable-report sets. The recursion includes
the cost of falling back at overflow and the option of reporting at the horizon.
-/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open FiniteExperiment Finset
open scoped BigOperators

def upperList {V} (b : Circuit V) : List (Circuit V)→Circuit V
  | [] => b
  | c::cs => cmax c (upperList b cs)
def lowerList {V} (b : Circuit V) : List (Circuit V)→Circuit V
  | [] => b
  | c::cs => cmin c (lowerList b cs)

private theorem upper_le {V} (x : V→ℝ) (b : Circuit V) (l : List (Circuit V)) (r : ℝ) :
    (upperList b l).eval x≤r ↔ b.eval x≤r ∧ ∀ a∈l,a.eval x≤r := by
  induction l <;> simp_all [upperList,max_le_iff] <;> tauto

private theorem le_lower {V} (x : V→ℝ) (b : Circuit V) (l : List (Circuit V)) (r : ℝ) :
    r≤(lowerList b l).eval x ↔ r≤b.eval x ∧ ∀ a∈l,r≤a.eval x := by
  induction l <;> simp_all [lowerList,le_min_iff] <;> tauto

variable {V I T Q Y O : Type} [Fintype I] [Encodable I] [DecidableEq I]
  [Fintype T] [Encodable T] [Fintype Q] [Encodable Q] [Inhabited Q] [Fintype Y] [Encodable Y] [Nonempty O]

def minAction (f : Q→Circuit V) := lowerList (f default) ((enumeration Q).map f)

theorem minAction_eval (x : V→ℝ) (f : Q→Circuit V) :
    (minAction f).eval x=least (fun a => (f a).eval x) := by
  classical
  apply le_antisymm
  · apply Finset.le_inf'
    intro a _
    have h := (le_lower x (f default) ((enumeration Q).map f) ((minAction f).eval x)).mp le_rfl
    exact h.2 _ (List.mem_map.mpr ⟨a,by simp,rfl⟩)
  · apply (le_lower ..).mpr
    refine ⟨inf'_le _ (mem_univ _),?_⟩
    intro c hc
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    exact inf'_le _ (mem_univ a)

def rewardCircuit (compatible : Finset I→Circuit V) (e : I→Circuit V) :=
  upperList (scalar 0) ((enumeration (Finset I)).map fun S =>
    (compatible S).mul (sumArray fun i => if i∈S then e i else scalar 0))

open Classical in
theorem reward_eval (x : V→ℝ) (ok : Finset I→Circuit V) (e : I→Circuit V) (g : I→O→Prop)
    (sound : ∀ s,(ok s).eval x=if ∃ a : O,∀ i∈s,g i a then 1 else 0)
    (en : ∀ i, 0≤(e i).eval x) :
    (rewardCircuit ok e).eval x=greatestReward g (fun i => (e i).eval x) := by
  have greatest := greatest_compatible_reward g (fun i => (e i).eval x) en
  have zero : 0≤greatestReward g (fun i => (e i).eval x) :=
    greatest.2 ⟨∅,Classical.choice inferInstance,by simp,by simp⟩
  let f := fun S : Finset I => (ok S).mul (sumArray fun i => if i∈S then e i else scalar 0)
  have spec (S : Finset I) : (f S).eval x=if ∃ a : O,∀ i∈S,g i a then ∑ i∈S,(e i).eval x else 0 := by
    simp only [f,Circuit.eval,sound,eval_sumArray]
    have arr (i : I) : (if i∈S then e i else scalar 0).eval x=if i∈S then (e i).eval x else 0 := by split_ifs <;> simp
    simp only [arr,Finset.sum_ite_mem,Finset.univ_inter]
    split_ifs <;> simp
  change (upperList (scalar 0) ((enumeration _).map f)).eval x=_
  apply le_antisymm
  · apply (upper_le ..).mpr
    refine ⟨by simpa using zero,?_⟩
    intro a ha
    obtain ⟨S,_,rfl⟩ := List.mem_map.mp ha
    rw [spec]
    split_ifs with existsReport
    · obtain ⟨z,hz⟩ := existsReport
      exact greatest.2 ⟨S,z,hz,rfl⟩
    · exact zero
  · obtain ⟨S,z,hz,eq⟩ := greatest.1
    have h := (upper_le x (scalar 0) ((enumeration _).map f) _).mp le_rfl
    have ub := h.2 (f S) (List.mem_map.mpr ⟨S,by simp,rfl⟩)
    rwa [spec,if_pos ⟨z,hz⟩,←eq] at ub

def stopCircuit (compat : Finset I→Circuit V) (U : Circuit V) (c : T→Circuit V) (e : I→Circuit V) :=
  cmin (U.mul (sumArray c)) (difference (sumArray e) (rewardCircuit compat e))

def priorCircuit (obs : T⊕I→Q→Option Y→Circuit V) (compat : Finset I→Circuit V) (U : Circuit V) :
    ℕ→(T→Circuit V)→(I→Circuit V)→Circuit V
  | 0,c,e => stopCircuit compat U c e
  | k+1,c,e =>
    cmin (stopCircuit compat U c e) ((sumArray c).add (minAction fun q =>
      (U.mul (sumArray fun i => (c i).mul (obs (.inl i) q none))).add
        (sumArray fun y => priorCircuit obs compat U k
          (fun i => (c i).mul (obs (.inl i) q (some y)))
          (fun j => (e j).mul (obs (.inr j) q (some y))))))

open Classical in
theorem priorCircuit_eval (x : V→ℝ) (obs : T⊕I→Q→Option Y→Circuit V) (compat : Finset I→Circuit V)
    (U : Circuit V) (k : ℕ) (c : T→Circuit V) (e : I→Circuit V)
    (p : T⊕I→Q→Lottery (Option Y)) (g : I→O→Prop)
    (law : ∀ i a b,(obs i a b).eval x=(p i a).mass b)
    (sound : ∀ S,(compat S).eval x=if ∃ a : O,∀ i∈S,g i a then 1 else 0)
    (en : ∀ i,0≤(e i).eval x) :
    (priorCircuit obs compat U k c e).eval x=boundedPriorValue p g (U.eval x) k
      (fun i => (c i).eval x) (fun i => (e i).eval x) := by
  have stop (cc : T→Circuit V) (ee : I→Circuit V) (he : ∀ i,0≤(ee i).eval x) :
      (stopCircuit compat U cc ee).eval x=stopPrice g (U.eval x) (fun i => (cc i).eval x) (fun i => (ee i).eval x) := by
    simp [stopCircuit,stopPrice,difference,Circuit.eval,reward_eval x compat ee g sound he,sub_eq_add_neg]
  induction k generalizing c e with
  | zero => rw [boundedPriorValue_zero]; exact stop _ _ en
  | succ k ih =>
    simp only [priorCircuit,eval_cmin,stop _ _ en,Circuit.eval,eval_sumArray,minAction_eval,law,boundedPriorValue_succ]
    congr 2
    apply congrArg (fun z : Q→ℝ => least z)
    funext a
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    have pos (i : I) : 0≤((e i).mul (obs (.inr i) a (some y))).eval x := by
      change 0≤(e i).eval x*(obs (.inr i) a (some y)).eval x
      rw [law]; exact mul_nonneg (en i) ((p _ a).nonneg _)
    simpa only [Circuit.eval,law] using ih
      (fun i => (c i).mul (obs (.inl i) a (some y))) (fun i => (e i).mul (obs (.inr i) a (some y))) pos

end GameUniqueness.EquilibriumCertificates.OrderedRing
