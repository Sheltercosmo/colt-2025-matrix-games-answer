import MatrixGames.EquilibriumCertificates.PolynomialCoefficientPrograms

/-! # Fraction-free polynomial remainders with a positive multiplier

Every division step cancels one formal leading position. The square of the
divisor's leading coefficient preserves the signs used in the Cauchy index.
-/
namespace GameUniqueness.EquilibriumCertificates.RealElimination
open LeanEval.ProgramVerification.RealClosedFieldQE Polynomial
open scoped Polynomial

def combine (l b : Term) (p q : Coeffs) : Coeffs :=
  List.zipWith (fun x y => plusTerm (timesTerm (timesTerm l l) x) (minusTerm (timesTerm (timesTerm l b) y))) p q

theorem combine_len (l b : Term) {p q : Coeffs} (len : p.length=q.length) :
    (combine l b p q).length=p.length := by simp [combine,len]

theorem desc_combine (e : Nat→ℝ) (l b : Term) (p q : Coeffs) (len : p.length=q.length) :
    desc e (combine l b p q)=C (l.eval e)^2*desc e p-C (l.eval e)*C (b.eval e)*desc e q := by
  induction p generalizing q with
  | nil => have hq : q=[] := List.length_eq_zero_iff.mp len.symm; subst q; simp [combine,desc,decode]
  | cons a p ih =>
    cases q with
    | nil => simp at len
    | cons d q =>
      have same : p.length=q.length := Nat.succ.inj len
      change desc e (_::combine l b p q)=_
      rw [desc_cons,desc_cons e a,desc_cons e d,ih q same,combine_len l b same,←same]
      simp only [plus_eval,times_eval,minus_eval,map_add,map_mul,map_neg]; ring

def reduceStep (l b : Term) (p q : Coeffs) : Coeffs :=
  combine l b q (p++List.replicate (q.length-p.length) (.const 0))

theorem step_len (l b : Term) (p q : Coeffs) (le : p.length≤q.length) :
    (reduceStep l b p q).length=q.length := by
  apply combine_len
  simp; omega

private theorem reduce_identity (e : Nat→ℝ) (l b : Term) (p q : Coeffs) (le : p.length≤q.length) :
    C (l.eval e)^2*desc e (b::q) =
    desc e (l::p)*(C (l.eval e)*C (b.eval e)*X^(q.length-p.length))+desc e (reduceStep l b p q) := by
  unfold reduceStep
  rw [desc_combine _ _ _ _ _ (by simp; omega),desc_pad,desc_cons,desc_cons]
  have powers : (X^(p.length):ℝ[X])*X^(q.length-p.length)=X^q.length := by
    rw [←pow_add]; congr 1; omega
  linear_combination -(C (l.eval e))^2*C (b.eval e)*powers

/-- Fuel is the length of the dividend. A zero coefficient never incurs a
runtime comparison. Specialization only enters the correctness theorem. -/
def pseudoRem (l : Term) (p : Coeffs) : ℕ→Coeffs→Coeffs
  | 0, q => q
  | _+1, [] => []
  | k+1, b::q => if p.length≤q.length then pseudoRem l p k (reduceStep l b p q) else b::q

theorem pseudoRem_spec (e : Nat→ℝ) (l : Term) (p : Coeffs) (fuel : ℕ) (q : Coeffs)
    (room : q.length≤fuel) :
    let r := pseudoRem l p fuel q
    r.length≤p.length ∧ ∃ (a : ℕ) (s : ℝ[X]),
      C (l.eval e)^(2*a)*desc e q=desc e (l::p)*s+desc e r := by
  induction fuel generalizing q with
  | zero =>
    have hz : q=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero room)
    subst q
    refine ⟨Nat.zero_le _,0,0,?_⟩
    simp [pseudoRem]
  | succ k ih =>
    cases q with
    | nil =>
      refine ⟨Nat.zero_le _,0,0,?_⟩
      simp [pseudoRem]
    | cons b q =>
      by_cases hp : p.length≤q.length
      · have len := step_len l b p q hp
        have next := ih (reduceStep l b p q) (by rw [len]; exact Nat.succ_le_succ_iff.mp room)
        obtain ⟨size,a,s,eq⟩ := next
        simp only [pseudoRem,if_pos hp]
        refine ⟨size,a+1,C (l.eval e)^(2*a)*(C (l.eval e)*C (b.eval e)*X^(q.length-p.length))+s,?_⟩
        rw [Nat.mul_add,Nat.mul_one,pow_add,mul_assoc,reduce_identity e l b p q hp]
        linear_combination eq
      · simp only [pseudoRem,if_neg hp]
        refine ⟨by simp; omega,0,0,?_⟩
        simp

end GameUniqueness.EquilibriumCertificates.RealElimination
