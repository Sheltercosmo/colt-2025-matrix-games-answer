import MatrixGames.EquilibriumCertificates.PaidOraclePlans

/-! # A finite environment list records one Boolean profile per direct answer -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment.PaidOracle
open Set Finset
open scoped BigOperators
noncomputable section
variable {T I Q Y O : Type} [Fintype T] [Fintype I] [Fintype Q] [Fintype Y] [Nonempty O]

abbrev Table (good : I→O→Prop) := Pure Q Y (Stop good) (Stop good)

def reportCode (good : I→O→Prop) : Unit⊕O→Stop good
  | .inl u => .inl u
  | .inr o => .inr ⟨signature good o,o,rfl⟩

def reportDecode (good : I→O→Prop) : Stop good→Unit⊕O
  | .inl u => .inl u
  | .inr s => .inr (representative good s)

omit [Fintype T] [Fintype Q] [Fintype Y] [Nonempty O] in
theorem report_roundtrip (good : I→O→Prop) (x : Stop good) : reportCode good (reportDecode good x)=x := by
  cases x with
  | inl x => rfl
  | inr s => exact congrArg Sum.inr (Subtype.ext (Classical.choose_spec s.property))

def codeTable (good : I→O→Prop) (p : Plan Q Y O) : (k : ℕ)→PublicHistory Q Y→Table (Q:=Q) (Y:=Y) good k
  | 0,h => reportCode good (finalChoice (p h))
  | k+1,h => (Sum.map (reportCode good) id (p h),fun q y => codeTable good p k (h++[(q,y)]))

def expandTable (good : I→O→Prop) : {k : ℕ}→Table (Q:=Q) (Y:=Y) good k→Plan Q Y O
  | 0,v,_ => .inl (reportDecode good v)
  | _+1,v,[] => Sum.map (reportDecode good) id v.1
  | _+1,v,(q,y)::h => expandTable good (v.2 q y) h

omit [Fintype T] [Fintype Q] [Fintype Y] [Nonempty O] in
theorem table_roundtrip (good : I→O→Prop) (k : ℕ) (v : Table (Q:=Q) (Y:=Y) good k) :
    codeTable good (expandTable good v) k []=v := by
  suffices aux : ∀ (h : PublicHistory Q Y) (p : Plan Q Y O),
      (∀ g,p (h++g)=expandTable good v g) → codeTable good p k h=v by
    exact aux [] _ (by simp)
  induction k with
  | zero =>
    intro h p eq
    have action : p h=.inl (reportDecode good v) := by simpa [expandTable] using eq []
    simp [codeTable,finalChoice,action,report_roundtrip]
  | succ k ih =>
    intro h p eq
    apply Prod.ext
    · change Sum.map (reportCode good) id (p h)=v.1
      rw [show p h=Sum.map (reportDecode good) id v.1 by simpa [expandTable] using eq []]
      cases v.1 <;> simp [report_roundtrip]
    · funext q y; apply ih (v.2 q y) (h++[(q,y)]) p
      intro g; simpa [List.append_assoc,expandTable] using eq ((q,y)::g)

def listEnvironment (obs : T⊕I→Q→Lottery (Option Y)) (good : I→O→Prop) (j : T⊕I) : Environment Q Y O where
  obs := obs j
  good := j.elim (fun _ => Set.univ) (fun i => {x | good i x})

def riskIndex : T⊕I→Bool := Sum.elim (fun _ => false) (fun _ => true)

omit [Fintype T] [Nonempty O] in
theorem table_charge (obs : T⊕I→Q→Lottery (Option Y)) (good : I→O→Prop) (U : ℝ)
    (p : Plan Q Y O) (k : ℕ) (h : PublicHistory Q Y) (j : T⊕I) :
    deterministicCharge (listEnvironment obs good j) U (riskIndex j) p k h =
      charge (boundedExperiment obs good U) (codeTable good p k h).policy j := by
  classical
  have eqStop (z : Unit⊕O) : stopValue U (riskIndex j) (listEnvironment obs good j).good z=
      stopCharge good U j (reportCode good z) := by
    cases j with
    | inl t => cases z <;> simp [stopValue,stopCharge,reportCode,riskIndex]
    | inr i =>
      cases z with
      | inl u => simp [stopValue,stopCharge,reportCode,riskIndex]
      | inr o => by_cases ok : good i o <;> simp [stopValue,stopCharge,reportCode,riskIndex,listEnvironment,ok,signature]
  induction k generalizing h with
  | zero => simpa [codeTable,Pure.policy,charge,pureLottery,boundedExperiment,deterministicCharge,ite_mul] using eqStop (finalChoice (p h))
  | succ k ih =>
    simp only [codeTable,Pure.policy,charge,pureLottery,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,deterministicCharge]
    cases act : p h with
    | inl z => simpa [boundedExperiment] using eqStop z
    | inr q =>
      simp only [Sum.elim_inr,Sum.map_inr,id_eq,Finset.mem_univ,if_true,ih]
      cases j <;> rfl

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment.PaidOracle
