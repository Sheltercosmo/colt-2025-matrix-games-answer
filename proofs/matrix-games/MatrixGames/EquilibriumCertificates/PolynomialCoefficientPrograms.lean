import MatrixGames.EquilibriumCertificates.RealPolynomialRootQueries

/-! # Executable coefficient lists for real quantifier elimination

Each coefficient is an integer-arithmetic term in the remaining variables.
The code manipulates syntax only. Its interpretation as a polynomial with
real coefficients is used to prove the identities behind elimination.
-/
namespace GameUniqueness.EquilibriumCertificates.RealElimination
open LeanEval.ProgramVerification.RealClosedFieldQE Polynomial
open scoped Polynomial

abbrev Coeffs := List Term

/-- Ground arithmetic is evaluated as integers while coefficients with free
variables retain their syntax. -/
def plusTerm : Term→Term→Term
  | .const k,.const j => .const (k+j)
  | a,b => .add a b

def timesTerm : Term→Term→Term
  | .const k,.const j => .const (k*j)
  | a,b => .mul a b

def minusTerm : Term→Term
  | .const k => .const (-k)
  | a => .neg a

@[simp] theorem plus_eval (e : ℕ→ℝ) (a b : Term) : (plusTerm a b).eval e=a.eval e+b.eval e := by
  cases a <;> cases b <;> simp [plusTerm,Term.eval]

@[simp] theorem times_eval (e : ℕ→ℝ) (a b : Term) : (timesTerm a b).eval e=a.eval e*b.eval e := by
  cases a <;> cases b <;> simp [timesTerm,Term.eval]

@[simp] theorem minus_eval (e : ℕ→ℝ) (a : Term) : (minusTerm a).eval e= -a.eval e := by
  cases a <;> simp [minusTerm,Term.eval]

def addCoeffs : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a, [] => a
  | a::p, b::q => plusTerm a b :: addCoeffs p q

def scaleCoeffs (a : Term) (q : Coeffs) : Coeffs := q.map (timesTerm a)
def negCoeffs (q : Coeffs) : Coeffs := q.map minusTerm

def mulCoeffs : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::p, q => addCoeffs (scaleCoeffs a q) (.const 0 :: mulCoeffs p q)

def derivativeCoeffs : Coeffs → Coeffs
  | [] => []
  | _::p => addCoeffs p (.const 0 :: derivativeCoeffs p)

def asCoeffs : Term → Coeffs
  | .var 0 => [.const 0, .const 1]
  | .var (k+1) => [.var k]
  | .const z => [.const z]
  | .add a b => addCoeffs (asCoeffs a) (asCoeffs b)
  | .mul a b => mulCoeffs (asCoeffs a) (asCoeffs b)
  | .neg a => negCoeffs (asCoeffs a)

noncomputable def decode (env : Nat→ℝ) : Coeffs → ℝ[X]
  | [] => 0
  | a::p => C (a.eval env) + X * decode env p

@[simp] theorem decode_add (e : Nat→ℝ) (p q : Coeffs) :
    decode e (addCoeffs p q)=decode e p+decode e q := by
  induction p generalizing q with
  | nil => simp [addCoeffs,decode]
  | cons a p ih =>
    cases q with
    | nil => simp [addCoeffs,decode]
    | cons b q => simp only [addCoeffs,decode,plus_eval,map_add,ih]; ring

@[simp] theorem decode_scale (e : Nat→ℝ) (a : Term) (p : Coeffs) :
    decode e (scaleCoeffs a p)=C (a.eval e)*decode e p := by
  induction p with
  | nil => simp [scaleCoeffs,decode]
  | cons b p ih =>
    change C ((timesTerm a b).eval e)+X*decode e (scaleCoeffs a p)=_
    rw [times_eval,ih,map_mul,decode]; ring

@[simp] theorem decode_neg (e : Nat→ℝ) (p : Coeffs) : decode e (negCoeffs p) = -decode e p := by
  induction p with
  | nil => simp [negCoeffs,decode]
  | cons a p ih =>
    change C ((minusTerm a).eval e)+X*decode e (negCoeffs p)=_
    rw [minus_eval,ih,map_neg,decode]; ring

@[simp] theorem decode_mul (e : Nat→ℝ) (p q : Coeffs) :
    decode e (mulCoeffs p q)=decode e p*decode e q := by
  induction p with
  | nil => simp [mulCoeffs,decode]
  | cons a p ih =>
    simp only [mulCoeffs,decode_add,decode_scale,decode,Term.eval,Int.cast_zero,map_zero,zero_add,ih]; ring

@[simp] theorem decode_derivative (e : Nat→ℝ) (p : Coeffs) :
    decode e (derivativeCoeffs p)=(decode e p).derivative := by
  induction p with
  | nil => simp [derivativeCoeffs,decode]
  | cons a p ih =>
    simp [derivativeCoeffs,decode,Term.eval,ih,derivative_mul]

theorem asCoeffs_correct (t : Term) (e : Nat→ℝ) (x : ℝ) :
    (decode e (asCoeffs t)).eval x=t.eval (cons x e) := by
  induction t with
  | var i => cases i <;> simp [asCoeffs,decode,Term.eval,cons]
  | const a => simp [asCoeffs,decode,Term.eval]
  | add a b ha hb => simp [asCoeffs,ha,hb,Term.eval]
  | mul a b ha hb => simp [asCoeffs,ha,hb,Term.eval]
  | neg a ha => simp [asCoeffs,ha,Term.eval]

theorem decode_append (e : Nat→ℝ) (p q : Coeffs) :
    decode e (p++q)=decode e p+X^p.length*decode e q := by
  induction p with
  | nil => simp [decode]
  | cons a p ih =>
    simp only [List.cons_append,decode,ih,List.length_cons,pow_succ]; ring

/-- Descending order makes division steps decrease a syntactic length even
when the formal leading coefficient specializes to zero. -/
noncomputable def desc (e : Nat→ℝ) (p : Coeffs) := decode e p.reverse

theorem desc_cons (e : Nat→ℝ) (a : Term) (p : Coeffs) :
    desc e (a::p)=C (a.eval e)*X^p.length+desc e p := by
  unfold desc
  rw [List.reverse_cons,decode_append]
  simp only [decode,mul_zero,add_zero,List.length_reverse]
  ring

theorem desc_pad (e : Nat→ℝ) (p : Coeffs) (k : ℕ) :
    desc e (p++List.replicate k (.const 0))=X^k*desc e p := by
  have zero (i : ℕ) : decode e (List.replicate i (.const 0))=0 := by
    induction i with
    | zero => simp [decode]
    | succ i ih => simp [List.replicate_succ,decode,Term.eval,ih]
  simp [desc,decode_append,zero]

end GameUniqueness.EquilibriumCertificates.RealElimination
