import MatrixGames.EquilibriumCertificates.SymbolicRootCounts
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Fin

/-! # Executable projection of a conjunction of polynomial sign conditions -/
namespace GameUniqueness.EquilibriumCertificates.RealElimination
open LeanEval.ProgramVerification.RealClosedFieldQE Polynomial Submission.Helpers
open scoped Polynomial BigOperators

def either (p q : Formula) := Formula.imp p.not q
def both (p q : Formula) := (Formula.imp p q.not).not
def switchOn (p l r : Formula) := either (both p l) (both p.not r)
def alternatives : List Formula → Formula
  | [] => .fals
  | f::fs => either f (alternatives fs)

@[simp] theorem either_iff (e : Nat→ℝ) (p q : Formula) :
    (either p q).Holds e ↔ p.Holds e ∨ q.Holds e := by
  classical
  simp [either,Formula.not,Formula.Holds,Classical.not_imp]
  tauto

@[simp] theorem both_iff (e : Nat→ℝ) (p q : Formula) :
    (both p q).Holds e ↔ p.Holds e ∧ q.Holds e := by classical simp [both,Formula.not,Formula.Holds]

theorem switch_iff (e : Nat→ℝ) (p l r : Formula) [Decidable (p.Holds e)] :
    (switchOn p l r).Holds e ↔ if p.Holds e then l.Holds e else r.Holds e := by
  classical
  by_cases h : p.Holds e <;> simp [switchOn,Formula.not,Formula.Holds,h]

theorem alternatives_iff (e : Nat→ℝ) (fs : List Formula) :
    (alternatives fs).Holds e ↔ ∃ f∈fs, f.Holds e := by
  induction fs with
  | nil => simp [alternatives,Formula.Holds]
  | cons f fs ih => simp [alternatives,ih]

theorem alternatives_qf (fs : List Formula) (qf : ∀ f∈fs,f.IsQF) : (alternatives fs).IsQF := by
  induction fs with
  | nil => trivial
  | cons f fs ih => exact ⟨⟨qf f (by simp),trivial⟩,ih (fun a ha => qf a (by simp [ha]))⟩

def positiveTest : Branch ℚ → Formula
  | .leaf x => if 0<x then .not .fals else .fals
  | .zero a l r => switchOn (.eq a (.const 0)) (positiveTest l) (positiveTest r)
  | .negative a l r => switchOn (.lt a (.const 0)) (positiveTest l) (positiveTest r)

theorem positiveTest_iff (e : Nat→ℝ) (t : Branch ℚ) :
    (positiveTest t).Holds e ↔ 0<t.read e := by
  classical
  induction t with
  | leaf x => by_cases h : 0<x <;> simp [positiveTest,h,Formula.not,Formula.Holds,Branch.read]
  | zero a l r hl hr =>
    simp only [positiveTest,switch_iff,Formula.Holds,Term.eval,Int.cast_zero,Branch.read]
    split_ifs <;> assumption
  | negative a l r hl hr =>
    simp only [positiveTest,switch_iff,Formula.Holds,Term.eval,Int.cast_zero,Branch.read]
    split_ifs <;> assumption

theorem positiveTest_qf (t : Branch ℚ) : (positiveTest t).IsQF := by
  induction t with
  | leaf x => by_cases h : 0<x <;> simp [positiveTest,h,Formula.not,Formula.IsQF]
  | zero a l r hl hr => simp [positiveTest,switchOn,either,both,Formula.not,Formula.IsQF,hl,hr]
  | negative a l r hl hr => simp [positiveTest,switchOn,either,both,Formula.not,Formula.IsQF,hl,hr]

def productCoeffs : List Coeffs→Coeffs
  | [] => [.const 1]
  | a::p => mulCoeffs a (productCoeffs p)

theorem product_spec (e : Nat→ℝ) (ps : List Coeffs) :
    decode e (productCoeffs ps)=(ps.map (decode e)).prod := by
  induction ps <;> simp_all [productCoeffs,decode,Term.eval]

def sampleCoeffs (p : Coeffs) : Coeffs :=
  let d := scaleCoeffs (.const (p.length+1 : ℕ)) (.const 0::p)
  mulCoeffs p (addCoeffs (mulCoeffs [.const 1,.const 0,.const 1] (derivativeCoeffs p)) (negCoeffs d))

theorem sample_spec (e : Nat→ℝ) (p : Coeffs) :
    decode e (sampleCoeffs p)=samplePoly (decode e p) p.length := by
  simp [sampleCoeffs,samplePoly,criticalPoly,decode,Term.eval] <;> ring_nf <;> simp

def projectSigns (cs : Requirements) : Formula :=
  alternatives (((cs.map Prod.fst).sublists).map fun ps =>
    positiveTest (countSigns (sampleCoeffs (productCoeffs ps)) cs [.const 1]))

theorem projectSigns_qf (cs : Requirements) : (projectSigns cs).IsQF := by
  apply alternatives_qf
  intro f hf
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
  apply positiveTest_qf

private theorem exists_mapped {α β : Type} (ps : List α) (f : α→β) (R : β→Prop) :
    (∃ z∈ps.map f,R z) ↔ ∃ p∈ps,R (f p) := by
  constructor
  · rintro ⟨z,h,ok⟩; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact ⟨p,hp,ok⟩
  · rintro ⟨p,h,ok⟩; exact ⟨_,List.mem_map.mpr ⟨p,h,rfl⟩,ok⟩

theorem projectSigns_iff (e : Nat→ℝ) (cs : Requirements) :
    (projectSigns cs).Holds e ↔ ∃ x : ℝ,matchesAt e x cs := by
  classical
  simp only [projectSigns,alternatives_iff,exists_mapped,positiveTest_iff,positive_count_iff]
  constructor
  · rintro ⟨_,_,x,_,ok⟩; exact ⟨x,ok⟩
  · rintro ⟨x,ok⟩
    let ps := cs.map Prod.fst
    let u := ps.filter (fun c => decide (decode e c ≠ 0))
    let f (k : Fin u.length) := decode e (u.get k)
    have members (c : Coeffs) : c∈u ↔ c∈ps ∧ decode e c≠0 := by simp [u]
    have active (k : Fin u.length) : f k ≠ 0 := ((members _).mp (List.get_mem ..)).2
    let a := productCoeffs u
    have prod : ∏ k, f k = decode e a := by
      rw [←List.prod_ofFn,show a=productCoeffs u from rfl,product_spec]
      congr 1
      change List.ofFn (decode e ∘ u.get)=_
      rw [←List.map_ofFn]
      simp
    have degree : (∏ k, f k).natDegree≤a.length := by
      rw [prod,natDegree_le_iff_degree_le]
      simpa [desc] using (desc_degree_lt e a.reverse).le
    obtain ⟨y,root,signs⟩ := exists_root_same_sign f active a.length degree x
    refine ⟨u,List.mem_sublists.mpr (List.filter_sublist ..),y,?_,?_⟩
    · rw [sample_spec,←prod]; exact root
    · intro c hc
      have pc : c.1∈ps := List.mem_map.mpr ⟨c,hc,rfl⟩
      by_cases nonzero : decode e c.1≠0
      · obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((members _).mpr ⟨pc,nonzero⟩)
        have h := signs j
        change SignType.sign ((decode e (u.get j)).eval y)=SignType.sign ((decode e (u.get j)).eval x) at h
        rw [hj] at h
        exact h.trans (ok c hc)
      · have zero := not_ne_iff.mp nonzero
        simpa [zero] using ok c hc

end GameUniqueness.EquilibriumCertificates.RealElimination
