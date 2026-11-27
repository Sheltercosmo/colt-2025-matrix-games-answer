import MatrixGames.EquilibriumCertificates.SignConditionProjection

/-! # Effective quantifier elimination over the reals

The output is actual syntax. Positive and negative propositional clauses
are projected one bound variable at a time using certified signed root counts.
-/
namespace GameUniqueness.EquilibriumCertificates.RealElimination
open LeanEval.ProgramVerification.RealClosedFieldQE Polynomial
open scoped Polynomial

abbrev Clauses := List Requirements

def signedAtom (a b : Term) (s : SignType) (positive : Bool) : Clauses :=
  let ps := asCoeffs (.add a (.neg b))
  let ss : List SignType := [.neg,.zero,.pos]
  (ss.filter (fun v => (v==s)==positive)).map fun v => [(ps,v)]

def combineClauses (p q : Clauses) : Clauses :=
  p.flatMap fun a => q.map fun b => a++b

def dnf : Formula→Bool→Clauses
  | .eq a b, y => signedAtom a b 0 y
  | .lt a b, y => signedAtom a b (-1) y
  | .fals, true => []
  | .fals, false => [[]]
  | .imp p q, true => dnf p false ++ dnf q true
  | .imp p q, false => combineClauses (dnf p true) (dnf q false)
  | .all _, _ => []

def satisfies (e : Nat→ℝ) (x : ℝ) (D : Clauses) := ∃ cs∈D,matchesAt e x cs

private theorem atom_iff (e : Nat→ℝ) (x : ℝ) (a b : Term) (s : SignType) (y : Bool) :
    satisfies e x (signedAtom a b s y) ↔
    ((SignType.sign (a.eval (cons x e)-b.eval (cons x e))==s)==y)=true := by
  let k := SignType.sign (a.eval (cons x e)-b.eval (cons x e))
  have all : k∈([.neg,.zero,.pos] : List SignType) := by cases k <;> simp
  constructor
  · rintro ⟨cs,h,m⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have sig := m _ (List.mem_cons_self ..)
    change SignType.sign ((decode e (asCoeffs (.add a (.neg b)))).eval x)=j at sig
    simp only [asCoeffs_correct,Term.eval,←sub_eq_add_neg] at sig
    rw [sig]
    exact (List.mem_filter.mp hj).2
  · intro ok
    refine ⟨_,List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨all,ok⟩,rfl⟩,?_⟩
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    simp [asCoeffs_correct,Term.eval,k,sub_eq_add_neg]

private theorem sat_append (e : Nat→ℝ) (x : ℝ) (p q : Clauses) :
    satisfies e x (p++q) ↔ satisfies e x p ∨ satisfies e x q := by
  simp only [satisfies,List.mem_append]; aesop

private theorem sat_combine (e : Nat→ℝ) (x : ℝ) (p q : Clauses) :
    satisfies e x (combineClauses p q) ↔ satisfies e x p ∧ satisfies e x q := by
  have append (a b : Requirements) : matchesAt e x (a++b) ↔ matchesAt e x a ∧ matchesAt e x b := by
    constructor
    · intro h; exact ⟨fun c hc => h c (List.mem_append_left b hc),fun c hc => h c (List.mem_append_right a hc)⟩
    · rintro ⟨ha,hb⟩ c hc; exact (List.mem_append.mp hc).elim (ha c) (hb c)
  constructor
  · rintro ⟨c,h,ok⟩
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mem
    exact ⟨⟨a,ha,(append a b).mp ok |>.1⟩,⟨b,mb,(append a b).mp ok |>.2⟩⟩
  · rintro ⟨⟨a,ha,ok⟩,⟨b,hb,good⟩⟩
    exact ⟨a++b,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,(append ..).mpr ⟨ok,good⟩⟩

private theorem propositional (p q : Prop) : ((¬p ∨ q) ↔ (p → q)) ∧ ((p ∧ ¬q) ↔ ¬(p→q)) := by tauto

theorem dnf_correct (e : Nat→ℝ) (x : ℝ) (f : Formula) (hf : f.IsQF) :
    (satisfies e x (dnf f true) ↔ f.Holds (cons x e)) ∧
    (satisfies e x (dnf f false) ↔ ¬f.Holds (cons x e)) := by
  classical
  induction f with
  | eq a b => simp [dnf,atom_iff,Formula.Holds,sign_eq_zero_iff,sub_eq_zero]
  | lt a b => simp [dnf,atom_iff,Formula.Holds,sign_eq_neg_one_iff]
  | fals => simp [dnf,satisfies,matchesAt,Formula.Holds]
  | all _ => exact False.elim hf
  | imp f g ih jh =>
    have l := ih hf.1
    have r := jh hf.2
    simp only [dnf,sat_append,sat_combine,l.1,l.2,r.1,r.2,Formula.Holds]
    exact propositional _ _

def project (φ : Formula) : Formula := alternatives ((dnf φ true).map projectSigns)

theorem project_qf (φ : Formula) : (project φ).IsQF := by
  apply alternatives_qf
  intro f hf
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
  apply projectSigns_qf

theorem project_iff (φ : Formula) (hq : φ.IsQF) (e : Nat→ℝ) :
    (project φ).Holds e ↔ ∃ x : ℝ,φ.Holds (cons x e) := by
  rw [project,alternatives_iff]
  constructor
  · rintro ⟨_,hf,h⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
    obtain ⟨x,good⟩ := (projectSigns_iff e c).mp h
    exact ⟨x,(dnf_correct e x φ hq).1.mp ⟨c,hc,good⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨c,hc,h⟩ := (dnf_correct e x φ hq).1.mpr h
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,(projectSigns_iff e c).mpr ⟨x,h⟩⟩

def eliminate : Formula→Formula
  | .lt a b => .lt a b
  | .eq a b => .eq a b
  | .fals => .fals
  | .imp f g => .imp (eliminate f) (eliminate g)
  | .all f => (project (eliminate f).not).not

theorem eliminate_qf (φ : Formula) : (eliminate φ).IsQF := by
  induction φ <;> simp_all [eliminate,Formula.IsQF,Formula.not,project_qf]

theorem eliminate_iff (φ : Formula) (e : Nat→ℝ) : (eliminate φ).Holds e ↔ φ.Holds e := by
  classical
  induction φ generalizing e with
  | all f ih =>
    have q : (eliminate f).not.IsQF := ⟨eliminate_qf _,trivial⟩
    change (¬ (project (eliminate f).not).Holds e) ↔ ∀ x, f.Holds (cons x e)
    rw [project_iff _ q]
    simp [Formula.not,Formula.Holds,ih]
  | imp f g ih jh => simp [eliminate,Formula.Holds,ih,jh]
  | _ => exact Iff.rfl

end GameUniqueness.EquilibriumCertificates.RealElimination
