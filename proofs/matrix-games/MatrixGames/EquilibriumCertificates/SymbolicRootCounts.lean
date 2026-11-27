import MatrixGames.EquilibriumCertificates.SymbolicCauchyIndex

/-! # Counting sign conditions at real roots by an executable arithmetic tree -/
namespace GameUniqueness.EquilibriumCertificates.RealElimination
open LeanEval.ProgramVerification.RealClosedFieldQE Polynomial Submission.Helpers
open scoped Polynomial BigOperators

abbrev Requirements := List (Coeffs × SignType)

def matchesAt (e : Nat→ℝ) (x : ℝ) (cs : Requirements) : Prop :=
  ∀ c∈cs, SignType.sign ((decode e c.1).eval x)=c.2

noncomputable def signedRoots (e : Nat→ℝ) (p : Coeffs) (cs : Requirements) (q : ℝ[X]) : ℚ := by
  classical
  exact ∑ x ∈ (decode e p).roots.toFinset, if matchesAt e x cs then (SignType.sign (q.eval x) : ℚ) else 0

def rawQuery (p q : Coeffs) : Branch ℚ :=
  indexTree p.length p.reverse (mulCoeffs (derivativeCoeffs p) q).reverse

theorem rawQuery_correct (e : Nat→ℝ) (p q : Coeffs) :
    (rawQuery p q).read e=signedRoots e p [] (decode e q) := by
  classical
  rw [rawQuery,indexTree_correct _ _ _ _ (by simp)]
  simp only [desc,List.reverse_reverse,decode_mul,decode_derivative,signedRoots,matchesAt,List.not_mem_nil,
    forall_false,implies_true,if_true]
  by_cases hz : decode e p=0
  · simp [hz,cauchyIndex]
  apply Finset.sum_congr rfl
  intro x hx
  exact localIndex_derivative_mul hz _ ((mem_roots hz).mp (Multiset.mem_toFinset.mp hx))

/-- Three scalar weights interpolate each sign indicator on the three possible signs. -/
def signWeight (s : SignType) : ℚ×ℚ×ℚ :=
  match s with
  | .neg => (0,-1/2,1/2)
  | .zero => (1,0,-1)
  | .pos => (0,1/2,1/2)

private theorem weights (s : SignType) : signWeight s=(weight₀ s,weight₁ s,weight₂ s) := by
  have hn : (-1:SignType) ≠ 0 := fun h => by cases h
  cases s <;> norm_num [signWeight,weight₀,weight₁,weight₂,hn,Ne.symm hn]

theorem signedRoots_cons (e : Nat→ℝ) (p a : Coeffs) (s : SignType) (cs : Requirements) (q : ℝ[X]) :
    signedRoots e p ((a,s)::cs) q =
      (signWeight s).1*signedRoots e p cs q +
      (signWeight s).2.1*signedRoots e p cs (q*decode e a) +
      (signWeight s).2.2*signedRoots e p cs (q*(decode e a)^2) := by
  classical
  rw [weights]
  simp only [signedRoots, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hm : matchesAt e x ((a,s)::cs) ↔ SignType.sign ((decode e a).eval x)=s ∧ matchesAt e x cs := by
    simp [matchesAt]
  by_cases hc : matchesAt e x cs
  · simp only [hm,hc,and_true,if_true,eval_mul,eval_pow,sign_mul,sign_pow,SignType.coe_mul,SignType.coe_pow]
    exact weighted_sign_indicator s _ _
  · simp [hm,hc]

def countSigns (p : Coeffs) : Requirements → Coeffs → Branch ℚ
  | [], q => rawQuery p q
  | (a,s)::cs,q =>
    let w := signWeight s
    (countSigns p cs q).bind fun u =>
      (countSigns p cs (mulCoeffs q a)).bind fun v =>
        (countSigns p cs (mulCoeffs q (mulCoeffs a a))).bind fun z =>
          .leaf (w.1*u+w.2.1*v+w.2.2*z)

theorem countSigns_correct (e : Nat→ℝ) (p : Coeffs) (cs : Requirements) (q : Coeffs) :
    (countSigns p cs q).read e = signedRoots e p cs (decode e q) := by
  induction cs generalizing q with
  | nil => exact rawQuery_correct .. 
  | cons a cs ih =>
    rcases a with ⟨a,s⟩
    simp only [countSigns,Branch.read_bind,Branch.read,ih,decode_mul,signedRoots_cons,pow_two]

theorem positive_count_iff (e : Nat→ℝ) (p : Coeffs) (cs : Requirements) :
    0<(countSigns p cs [.const 1]).read e ↔ ∃ x∈(decode e p).roots.toFinset,matchesAt e x cs := by
  classical
  rw [countSigns_correct]
  simp only [signedRoots,decode,Term.eval,Int.cast_one,map_one,mul_zero,add_zero,eval_one,sign_one,SignType.coe_one]
  constructor
  · intro h
    by_contra! no
    have z := Finset.sum_eq_zero (fun x hx => if_neg (no x hx) : ∀ x∈(decode e p).roots.toFinset,(if matchesAt e x cs then (1:ℚ) else 0)=0)
    rw [z] at h; exact lt_irrefl _ h
  · rintro ⟨x,hx,ok⟩
    exact Finset.sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨x,hx,by simp [ok]⟩

end GameUniqueness.EquilibriumCertificates.RealElimination
