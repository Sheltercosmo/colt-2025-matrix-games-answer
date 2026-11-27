import MatrixGames.EquilibriumCertificates.ConstantSignTests

/-! # A computable signed-remainder tree for parametric Cauchy indices -/
namespace GameUniqueness.EquilibriumCertificates.RealElimination
open LeanEval.ProgramVerification.RealClosedFieldQE Polynomial Submission.Helpers
open scoped Polynomial

inductive Branch (α : Type) where
  | leaf : α → Branch α
  | zero : Term → Branch α → Branch α → Branch α
  | negative : Term → Branch α → Branch α → Branch α
deriving Repr

def Branch.bind (b : Branch α) (f : α→Branch β) : Branch β :=
  match b with
  | .leaf x => f x
  | .zero a l r => .zero a (l.bind f) (r.bind f)
  | .negative a l r => .negative a (l.bind f) (r.bind f)

noncomputable def Branch.read (e : Nat→ℝ) : Branch α → α
  | .leaf x => x
  | .zero a l r => if a.eval e=0 then l.read e else r.read e
  | .negative a l r => if a.eval e<0 then l.read e else r.read e

@[simp] theorem Branch.read_bind (e : Nat→ℝ) (b : Branch α) (f : α→Branch β) :
    (b.bind f).read e=(f (b.read e)).read e := by
  induction b <;> simp only [Branch.bind,Branch.read] <;> split <;> simp_all

/-- Ground coefficients select a single continuation before it is constructed. -/
def zeroCase (a : Term) (l r : Unit→Branch α) : Branch α :=
  match constantTerm a with
  | some z => if z=0 then l () else r ()
  | none => .zero a (l ()) (r ())

def negCase (a : Term) (l r : Unit→Branch α) : Branch α :=
  match constantTerm a with
  | some z => if z<0 then l () else r ()
  | none => .negative a (l ()) (r ())

theorem read_zeroCase (e : ℕ→ℝ) (a : Term) (l r : Unit→Branch α) :
    (zeroCase a l r).read e=if a.eval e=0 then (l ()).read e else (r ()).read e := by
  cases h : constantTerm a with
  | none => simp [zeroCase,h,Branch.read]
  | some z => by_cases hz : z=0 <;> simp [zeroCase,h,hz,constantTerm_sound e a z h]

theorem read_negCase (e : ℕ→ℝ) (a : Term) (l r : Unit→Branch α) :
    (negCase a l r).read e=if a.eval e<0 then (l ()).read e else (r ()).read e := by
  cases h : constantTerm a with
  | none => simp [negCase,h,Branch.read]
  | some z => by_cases hz : z<0 <;> simp [negCase,h,hz,constantTerm_sound e a z h]

def jump : Coeffs→Branch ℚ
  | [] => .leaf 0
  | a::p => zeroCase a (fun _ => jump p) (fun _ => if Odd p.length then negCase a (fun _ => .leaf (-1)) (fun _ => .leaf 1) else .leaf 0)

theorem desc_degree_lt (e : Nat→ℝ) (p : Coeffs) : (desc e p).degree<(p.length : WithBot ℕ) := by
  induction p with
  | nil => simp [desc,decode]
  | cons a p ih =>
    rw [desc_cons]; apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact (degree_C_mul_X_pow_le _ _).trans_lt (by norm_cast; simp)
    · exact ih.trans (by norm_cast; simp)

theorem jump_correct (e : Nat→ℝ) (p : Coeffs) : (jump p).read e=polyJumpSum (desc e p) := by
  induction p with
  | nil => simp [jump,Branch.read,desc,decode,polyJumpSum]
  | cons a p ih =>
    let x := a.eval e
    rw [jump,read_zeroCase]
    by_cases az : a.eval e=0
    · rw [if_pos az]; simpa only [desc_cons,az,map_zero,zero_mul,zero_add] using ih
    · rw [if_neg az,polyJumpSum_eq,desc_cons]
      have ltD : (desc e p).degree<(C (a.eval e)*X^p.length).degree := by
        rw [degree_C_mul_X_pow _ az]; exact desc_degree_lt .. 
      rw [natDegree_eq_of_degree_eq_some ((degree_add_eq_left_of_degree_lt ltD).trans (degree_C_mul_X_pow _ az)),
        add_comm (C (a.eval e)*X^p.length) (desc e p),leadingCoeff_add_of_degree_lt ltD,leadingCoeff_C_mul_X_pow]
      split_ifs with ho
      · simp only [read_negCase,Branch.read]
        split_ifs with neg
        · simp [sign_neg neg]
        · have pos := lt_of_le_of_ne (le_of_not_gt neg) (Ne.symm az)
          simp [sign_pos pos]
      · rfl

def descMul (p q : Coeffs) := (mulCoeffs p.reverse q.reverse).reverse

theorem descMul_spec (e : Nat→ℝ) (p q : Coeffs) : desc e (descMul p q)=desc e p*desc e q := by
  simp [descMul,desc]

def indexTree : ℕ→Coeffs→Coeffs→Branch ℚ
  | 0, _, _ => .leaf 0
  | _+1, [], _ => .leaf 0
  | _+1, [_], _ => .leaf 0
  | k+1, a::b::p, q =>
    let tail := b::p
    let den := a::tail
    let r := pseudoRem a tail q.length q
    zeroCase a (fun _ => indexTree k tail q)
      (fun _ => (jump (descMul den r)).bind fun j => (indexTree k r den).bind fun i => .leaf (j-i))

theorem indexTree_correct (e : Nat→ℝ) (k : ℕ) (p q : Coeffs) (room : p.length≤k) :
    (indexTree k p q).read e=cauchyIndex (desc e p) (desc e q) := by
  induction k generalizing p q with
  | zero =>
    have z : p=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero room)
    subst p; simp [indexTree,Branch.read,desc,decode,cauchyIndex]
  | succ k ih =>
    cases p with
    | nil => simp [indexTree,Branch.read,desc,decode,cauchyIndex]
    | cons a tail =>
      cases tail with
      | nil => rw [indexTree,Branch.read,cauchyIndex_of_natDegree_zero (by simp [desc_cons,desc,decode])]
      | cons b p =>
        let t := b::p
        let den := a::t
        let r := pseudoRem a t q.length q
        have fit : t.length≤k := Nat.succ_le_succ_iff.mp room
        have spec := pseudoRem_spec e a t q.length q (le_refl _)
        change r.length≤t.length ∧ _ at spec
        obtain ⟨size,w,s,eq⟩ := spec
        change C (a.eval e)^(2*w)*desc e q=desc e den*s+desc e r at eq
        rw [indexTree,read_zeroCase]
        change (if a.eval e=0 then (indexTree k t q).read e else _) = cauchyIndex (desc e den) (desc e q)
        split_ifs with az
        · rw [ih _ _ fit]; simp [den,desc_cons,az]
        · simp only [Branch.read_bind,Branch.read,jump_correct,descMul_spec,ih _ _ (size.trans fit)]
          have pos : 0<(a.eval e)^(2*w) := by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero az) _
          have eql : cauchyIndex (desc e den) (desc e q)=cauchyIndex (desc e den) (desc e r) := by
            rw [←cauchyIndex_C_mul_pos (desc e den) (desc e q) pos, map_pow,eq,add_comm,cauchyIndex_add_mul]
          change polyJumpSum (desc e den*desc e r)-(indexTree k r den).read e=cauchyIndex (desc e den) (desc e q)
          rw [ih r den (size.trans fit),eql]
          linarith only [cauchyIndex_reciprocal (desc e den) (desc e r)]

end GameUniqueness.EquilibriumCertificates.RealElimination
