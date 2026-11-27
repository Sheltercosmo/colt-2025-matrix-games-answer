import MatrixGames.EquilibriumCertificates.FiniteLatticeRestrictions

/-! # Exact compression and extension of private contingency tables -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
open Set Finset
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {I Q Y O : Type} [Fintype I] [Fintype Q] [DecidableEq Y] [Nonempty O]

abbrev accepts (E : I→Environment Q Y O) := fun (i : I) (o : O) => o∈(E i).good
abbrev Table (E : I→Environment Q Y O) := Pure Q (commonBins E) (Profile (accepts E)) Unit

def codeAction (E : I→Environment Q Y O) : (O⊕Q)→Profile (accepts E)⊕Q
  | .inl o => .inl ⟨signature (accepts E) o,o,rfl⟩
  | .inr q => .inr q

def decodeAction (E : I→Environment Q Y O) : (Profile (accepts E)⊕Q)→O⊕Q
  | .inl s => .inl (representative (accepts E) s)
  | .inr q => .inr q

omit [Fintype Q] [DecidableEq Y] [Nonempty O] in
theorem action_roundtrip (E : I→Environment Q Y O) (a : Profile (accepts E)⊕Q) :
    codeAction E (decodeAction E a)=a := by
  cases a with
  | inr q => rfl
  | inl s => exact congrArg Sum.inl (Subtype.ext (Classical.choose_spec s.property))

def codeTable (E : I→Environment Q Y O) (p : Plan Q Y O) :
    (k : ℕ)→PublicHistory Q Y→Table E k
  | 0,_ => ()
  | k+1,h => (codeAction E (p h),fun q y => codeTable E p k (h++[(q,y.val)]))

def expandTable (E : I→Environment Q Y O) : {k : ℕ}→Table E k→Plan Q Y O
  | 0,_,_ => .inl (Classical.choice inferInstance)
  | _+1,v,[] => decodeAction E v.1
  | _+1,v,(q,y)::h => if hy : y∈commonBins E then expandTable E (v.2 q ⟨y,hy⟩) h
                        else .inl (Classical.choice inferInstance)

theorem table_roundtrip (E : I→Environment Q Y O) (k : ℕ) (v : Table E k) :
    codeTable E (expandTable E v) k []=v := by
  suffices localEq : ∀ (h : PublicHistory Q Y) (p : Plan Q Y O),
      (∀ g,p (h++g)=expandTable E v g) → codeTable E p k h=v by
    exact localEq [] _ (by simp)
  induction k with
  | zero => intro h p _; exact @Subsingleton.elim Unit _ _ _
  | succ k ih =>
    intro h p eq
    apply Prod.ext
    · change codeAction E (p h)=v.1
      rw [show p h=decodeAction E v.1 by simpa [expandTable] using eq [],action_roundtrip]
    · funext q y
      apply ih (v.2 q y) (h++[(q,y.val)]) p
      intro g
      simpa [List.append_assoc,expandTable,y.property] using eq ((q,y.val)::g)

private def idx (err : Bool) (i : I) : I⊕I := if err then .inr i else .inl i

abbrev localExperiment (E : I→Environment Q Y O) := priorExperiment (observations E) (accepts E)

omit [Nonempty O] in
theorem code_charge_nonneg (E : I→Environment Q Y O) (k : ℕ) (v : Table E k) (i : I⊕I) :
    0≤charge (localExperiment E) v.policy i := by
  classical
  induction k generalizing i with
  | zero => simp [Pure.policy,charge,pureLottery,localExperiment,priorExperiment]
  | succ k ih =>
    simp only [Pure.policy,charge,pureLottery,ite_mul,one_mul,zero_mul,sum_ite_eq',Finset.mem_univ,if_true]
    cases h : v.1 with
    | inl s => cases i <;> simp [localExperiment,priorExperiment]; split <;> norm_num
    | inr q =>
      simp only [Finset.mem_univ,if_true]
      have nn (j : I) : 0≤∑ y : commonBins E, (observations E j q).mass y*charge (localExperiment E) (v.2 q y).policy (idx false j) :=
        sum_nonneg fun y _ => mul_nonneg ((observations E j q).nonneg y) (ih _ _)
      cases i with
      | inl j => exact add_nonneg zero_le_one (nn j)
      | inr j =>
        exact add_nonneg le_rfl (sum_nonneg fun y _ => mul_nonneg ((observations E j q).nonneg y) (ih _ _))

omit [Nonempty O] in
/-- The deterministic full-history rule and its finitely encoded pure plan
have exactly the same charges at every environment in the finite list. -/
theorem table_charge (E : I→Environment Q Y O) (p : Plan Q Y O) (err : Bool)
    (k : ℕ) (h : PublicHistory Q Y) (i : I) :
    deterministicCharge err (E i) p k h =
      ENNReal.ofReal (charge (localExperiment E) (codeTable E p k h).policy (if err then .inr i else .inl i)) := by
  classical
  induction k generalizing h with
  | zero => simp [deterministicCharge,codeTable,Pure.policy,charge,pureLottery,localExperiment,priorExperiment]
  | succ k ih =>
    simp only [codeTable,Pure.policy,charge,pureLottery,ite_mul,one_mul,zero_mul,sum_ite_eq',Finset.mem_univ,if_true,deterministicCharge]
    cases a : p h with
    | inl o =>
      by_cases good : o∈(E i).good <;> cases err <;> simp [codeAction,signature,accepts,good,localExperiment,priorExperiment]
    | inr q =>
      let j : I⊕I := if err then .inr i else .inl i
      have main :
          (∑ y∈(E i).bins q,(↑((E i).prob q y):ℝ≥0∞)*deterministicCharge err (E i) p k (h++[(q,y)])) =
            ENNReal.ofReal (∑ y : commonBins E,(observations E i q).mass y*
              charge (localExperiment E) (codeTable E p k (h++[(q,y.val)])).policy j) := by
        let f := fun y => (↑((E i).prob q y):ℝ≥0∞)*deterministicCharge err (E i) p k (h++[(q,y)])
        rw [←sum_common E i q f (fun y hy => by simp [f,(E i).outside q y hy]),
          ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg ((observations E i q).nonneg y) (code_charge_nonneg E _ _ j))]
        apply sum_congr rfl; intro y _
        dsimp only [f]
        rw [ih,ENNReal.ofReal_mul ((observations E i q).nonneg y)]
        simp only [observations,ENNReal.ofReal_coe_nnreal,j]
      cases err
      · simp only [codeAction,Finset.mem_univ,if_true,Bool.false_eq_true,if_false,localExperiment,priorExperiment,
          Sum.elim_inl,SubLottery.mass_coe] at *
        rw [ENNReal.ofReal_add zero_le_one,ENNReal.ofReal_one]
        · exact congrArg (1+·) main
        · exact sum_nonneg fun y _ => mul_nonneg ((observations E i q).nonneg y)
            (code_charge_nonneg E k (codeTable E p k (h++[(q,y.val)])) (.inl i))
      · simpa only [j,codeAction,Finset.mem_univ,if_true,localExperiment,priorExperiment,Sum.elim_inr,
          SubLottery.mass_coe,zero_add] using main

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment.Lattice
