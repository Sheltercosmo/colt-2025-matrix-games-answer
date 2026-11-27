import MatrixGames.EquilibriumCertificates.PhysicalPriorPriceCircuit
import MatrixGames.EquilibriumCertificates.BoundedPriorPointwiseCost

/-! # Deciding the upper cuts of the bounded finite-prior supremum -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open AdaptiveExperiment AdaptiveExperiment.FiniteChannel AdaptiveExperiment.FiniteChannel.PaidFeedback
  RealElimination FiniteExperiment EnvironmentPrior

open scoped ENNReal BigOperators
variable {n m k : ℕ} [NeZero n] [NeZero m] {η ξ : ℚ}

def priorGuard (n m k : ℕ) (η ξ : ℚ) (U : ℕ) (α : ℚ) : Formula ℕ :=
  let π (t : Assignments n m η ξ) := variableAt (position (weightVar (k:=k) t))
  let z := variableAt (position (multiplierVar (n:=n) (m:=m) (k:=k) (η:=η) (ξ:=ξ)))
  .conj (compare (scalar 1) (strategyBit π))
    (.conj (compare (scalar 0) z) (compare z (scalar (U/α))))

omit [NeZero n] [NeZero m] in
theorem priorGuard_iff (w : PriorVariables n m k η ξ→ℝ) (e : ℕ→ℝ) (U : ℕ) (α : ℚ) :
    (priorGuard n m k η ξ U α).holds (fill w e) ↔
      IsStrategy (fun i => w (weightVar i)) ∧ 0≤w multiplierVar ∧ w multiplierVar≤(U:ℝ)/(α:ℝ) := by
  classical
  simp only [priorGuard,Formula.holds,compare_holds,eval_strategyBit,eval_var,fill_position,eval_scalar,
    Rat.cast_zero,Rat.cast_one,Rat.cast_div,Rat.cast_natCast]
  split_ifs <;> simp_all

def queryListPrice (η ξ : ℚ) (W : Finset ℤ) (o : Cell n m→ℚ) (h r : ℚ) (A : Fin n→Fin m→ℚ)
    (ε α : ℚ) (k U H : ℕ) (f : ℚ) (ds : Fin k→Assignments n m η ξ) :
    LeanEval.ProgramVerification.RealClosedFieldQE.Formula :=
  let V := PriorVariables n m k η ξ
  let cost := packetPrice η ξ W o h r A ε α k U H ds
  allBlock (Fintype.card V) (.imp (encode id (priorGuard n m k η ξ U α)) (encode id (compare cost (scalar f))))

def decideListPrice (η ξ : ℚ) (W : Finset ℤ) (o : Cell n m→ℚ) (h r : ℚ) (A : Fin n→Fin m→ℚ)
    (ε α : ℚ) (k U H : ℕ) (f : ℚ) : Bool :=
  (enumeration (Fin k→Assignments n m η ξ)).all
    fun ds => decideFormula (queryListPrice η ξ W o h r A ε α k U H f ds)

private theorem all_fills {S : Type} [Fintype S] [Encodable S] (q : LeanEval.ProgramVerification.RealClosedFieldQE.Formula)
    (e : ℕ→ℝ) : (allBlock (Fintype.card S) q).Holds e ↔ ∀ w : S→ℝ,q.Holds (fill w e) := by
  rw [allBlock_iff]
  constructor
  · exact fun h w => h _
  · intro h x
    let w := fun s : S => x (Encodable.fintypeEquivFin s)
    simpa only [fill,w,Equiv.apply_symm_apply] using h w

theorem decideListPrice_iff (ep : 0<η) (xp : 0<ξ) (W : Finset ℤ) (o : Cell n m→ℚ)
    {h r : ℚ} (hp : 0<h) (rp : 0<r) (A : Fin n→Fin m→ℚ) (ε α : ℚ) (k U H : ℕ) {f : ℚ} (fp : 0≤f) :
    let enc := gridEncoder W (fun a => (o a:ℝ)) (h:ℝ) (r:ℝ) (Rat.cast_pos.mpr rp)
    decideListPrice η ξ W o h r A ε α k U H f=true ↔
      listValue enc ep xp (fun i j => (A i j:ℝ)) (ε:ℝ) (α:ℝ) U H k≤ENNReal.ofReal (f:ℝ) := by
  classical
  let enc := gridEncoder W (fun a => (o a:ℝ)) (h:ℝ) (r:ℝ) (Rat.cast_pos.mpr rp)
  let V := PriorVariables n m k η ξ
  let T := Assignments n m η ξ
  let Θ := Alternatives n m η ξ
  let e : ℕ→ℝ := fun _ => 0
  let code := fun (ds : Fin k→T) => packetPrice η ξ W o h r A ε α k U H ds
  let guard := priorGuard n m k η ξ U α
  have base : decideListPrice η ξ W o h r A ε α k U H f=true ↔
      ∀ (ds : Fin k→T) (w : V→ℝ), guard.holds (fill w e) → (code ds).eval (fill w e)≤(f:ℝ) := by
    simp only [decideListPrice,List.all_eq_true,mem_enumeration,true_implies,decideFormula_correct]
    apply forall_congr'
    intro ds
    change (allBlock (Fintype.card V) _).Holds e ↔ _
    rw [all_fills (S:=V)]
    apply forall_congr'
    intro w
    change ((encode id guard).Holds (fill w e) → (encode id (compare (code ds) (scalar f))).Holds (fill w e)) ↔ _
    simp only [encode_iff,Function.comp_id,id_eq,compare_holds,eval_scalar]
  dsimp only
  rw [base]
  change _ ↔ (⨆ s : EqualPrice T Θ k (U:ℝ) (α:ℝ), ENNReal.ofReal (listPrice _ _ _ _ _ _ s))≤_
  rw [iSup_le_iff]
  have fn : 0≤(f:ℝ) := by exact_mod_cast fp
  constructor
  · intro hall s
    let w : V→ℝ := Sum.elim s.target.mass (Sum.elim
      (fun z : Fin k×Cell n m => (s.environments z.1).1 z.2.1 z.2.2) (fun _ => s.multiplier))
    let ds := fun i => (s.environments i).2
    have wg : guard.holds (fill w e) := (priorGuard_iff ..).mpr ⟨⟨s.target.nonneg,s.target.total⟩,s.nonnegative,s.cap⟩
    have b := hall ds w wg
    rw [show code ds=packetPrice η ξ W o h r A ε α k U H ds from rfl,
      packetPrice_correct ep xp W o hp rp A ε α U H ds w e s.nonnegative] at b
    exact ENNReal.ofReal_le_ofReal b
  · intro hall ds w valid
    obtain ⟨π,nn,cap⟩ := (priorGuard_iff ..).mp valid
    let s : EqualPrice T Θ k (U:ℝ) (α:ℝ) :=
      ⟨⟨(fun i => w (weightVar i)),π.1,π.2⟩,(fun i => (unpack w i,ds i)),w multiplierVar,nn,cap⟩
    rw [show code ds=packetPrice η ξ W o h r A ε α k U H ds from rfl,
      packetPrice_correct ep xp W o hp rp A ε α U H ds w e nn]
    exact (ENNReal.ofReal_le_ofReal_iff fn).mp (hall s)

end GameUniqueness.EquilibriumCertificates.OrderedRing
