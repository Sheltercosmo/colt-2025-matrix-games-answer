import MatrixGames.EquilibriumCertificates.FinitePriorPriceCircuit
import MatrixGames.EquilibriumCertificates.CommonReportFeasibilityCircuit
import MatrixGames.EquilibriumCertificates.CompactOracleValue
import MatrixGames.EquilibriumCertificates.EqualPriceDuality
import MatrixGames.EquilibriumCertificates.PhysicalFeasibilityCircuit

/-! # Piecewise polynomial evaluation of a physical finite-list price -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open AdaptiveExperiment AdaptiveExperiment.FiniteChannel AdaptiveExperiment.FiniteChannel.PaidFeedback
  RealElimination FiniteExperiment EnvironmentPrior
open scoped ENNReal BigOperators

abbrev PriorNames (T : Type) (k n m : ℕ) := T ⊕ ((Fin k × Cell n m) ⊕ Unit)
def position {S : Type} [Fintype S] [Encodable S] (s : S) : ℕ := (Encodable.fintypeEquivFin s).val
def fill {S : Type} [Fintype S] [Encodable S] (w : S→ℝ) (e : ℕ→ℝ) :=
  extend (fun i => w (Encodable.fintypeEquivFin.symm i)) e

@[simp] theorem fill_position {S : Type} [Fintype S] [Encodable S] (w : S→ℝ) (e : ℕ→ℝ) (s : S) :
    fill w e (position s)=w s := by
  unfold fill position
  rw [extend_idx,Equiv.symm_apply_apply]

variable {n m k : ℕ} [NeZero n] [NeZero m] {η ξ : ℚ}
abbrev PriorVariables (n m k : ℕ) (η ξ : ℚ) := PriorNames (Assignments n m η ξ) k n m

def weightVar (t : Assignments n m η ξ) : PriorVariables n m k η ξ := .inl t
def entryVar (j : Fin k) (i : Cell n m) : PriorVariables n m k η ξ := .inr (.inl (j,i))
def multiplierVar : PriorVariables n m k η ξ := .inr (.inr ())

def packetPrice (η ξ : ℚ) (W : Finset ℤ) (o : Cell n m→ℚ) (h r : ℚ) (A : Fin n→Fin m→ℚ)
    (ε α : ℚ) (k U H : ℕ) (ds : Fin k→Assignments n m η ξ) : Circuit ℕ :=
  let D := gridChannels η ξ W o h r
  let B (j : Fin k) (i : Fin n) (b : Fin m) := position (entryVar (η:=η) (ξ:=ξ) j (i,b))
  let π (i : Assignments n m η ξ) := variableAt (position (weightVar (k:=k) i))
  let mult := variableAt (position (multiplierVar (n:=n) (m:=m) (k:=k) (η:=η) (ξ:=ξ)))
  let ch (s : Assignments n m η ξ ⊕ Fin k) (a : Cell n m) :=
    s.elim (fun t => channelCircuit D t a (scalar (A a.1 a.2)))
      (fun j => channelCircuit D (ds j) a (variableAt (B j a.1 a.2)))
  difference (priorCircuit ch (fun S => blockBit (commonQuery B ε S)) (scalar U) H π
    (fun _ => mult.mul (scalar ((k:ℚ)⁻¹)))) ((scalar α).mul mult)

def unpack (w : PriorVariables n m k η ξ→ℝ) (j : Fin k) (i : Fin n) (b : Fin m) := w (entryVar j (i,b))

theorem packetPrice_correct (ep : 0<η) (xp : 0<ξ) (W : Finset ℤ) (o : Cell n m→ℚ)
    {h r : ℚ} (hp : 0<h) (rp : 0<r) (A : Fin n→Fin m→ℚ) (ε α : ℚ) (U H : ℕ)
    (ds : Fin k→Assignments n m η ξ) (w : PriorVariables n m k η ξ→ℝ) (e : ℕ→ℝ)
    (nn : 0≤w multiplierVar) :
    let enc := gridEncoder W (fun a => (o a:ℝ)) (h:ℝ) (r:ℝ) (Rat.cast_pos.mpr rp)
    let t := channelsAt enc ep xp (fun i j => (A i j:ℝ))
    let u := fun j => channelsAt enc ep xp (unpack w j) (ds j)
    let g := fun j (z : SimplexReport n m) => Good (unpack w j) (ε:ℝ) z.1.val z.2.val
    (packetPrice η ξ W o h r A ε α k U H ds).eval (fill w e) =
      boundedPriorValue (Sum.elim t u) g (U:ℝ) H (fun i => w (weightVar i))
        (fun _ => w multiplierVar/k) - (α:ℝ)*w multiplierVar := by
  classical
  let enc := gridEncoder W (fun a => (o a:ℝ)) (h:ℝ) (r:ℝ) (Rat.cast_pos.mpr rp)
  let D := gridChannels η ξ W o h r
  let x := fill w e
  let B (j : Fin k) (i : Fin n) (b : Fin m) := position (entryVar (η:=η) (ξ:=ξ) j (i,b))
  let P := Sum.elim (channelsAt enc ep xp (fun i j => (A i j:ℝ)))
    (fun j => channelsAt enc ep xp (unpack w j) (ds j))
  let g := fun j (z : SimplexReport n m) => Good (unpack w j) (ε:ℝ) z.1.val z.2.val
  let ch (s : Assignments n m η ξ ⊕ Fin k) (a : Cell n m) :=
    s.elim (fun t => channelCircuit D t a (scalar (A a.1 a.2) : Circuit ℕ))
      (fun j => channelCircuit D (ds j) a (variableAt (B j a.1 a.2)))
  have law (i a y) : (ch i a y).eval x=(P i a).mass y := by
    cases i with
    | inl t =>
      apply (eval_channelCircuit D (gridChannels_valid η ξ W o hp rp) _ _ _ _ _).trans
      exact symbol_evaluation ep xp W o hp rp t a (fun i j => (A i j:ℝ)) y
    | inr j =>
      change (channelCircuit D (ds j) a (variableAt (B j a.1 a.2)) y).eval x=_
      rw [eval_channelCircuit D (gridChannels_valid η ξ W o hp rp),eval_var]
      change (channelLaw D (ds j) a (fill w e (position (entryVar j a)))).real {y}=_
      rw [fill_position]; exact symbol_evaluation ep xp W o hp rp (ds j) a (unpack w j) y
  have compat (s : Finset (Fin k)) : (blockBit (commonQuery B ε s)).eval x=if ∃ z,∀ i∈s,g i z then 1 else 0 := by
    rw [blockBit_value,commonQuery_iff]
    simp only [B,x,fill_position,g,unpack]
    rfl
  let evar : Circuit ℕ := variableAt (position (multiplierVar (n:=n) (m:=m) (k:=k) (η:=η) (ξ:=ξ)))
  have wg : (evar.mul (scalar ((k:ℚ)⁻¹))).eval x=w multiplierVar/k := by
    simp [evar,x,Circuit.eval,div_eq_mul_inv]
  have nonneg (_ : Fin k) : 0≤(evar.mul (scalar ((k:ℚ)⁻¹))).eval x := by rw [wg]; positivity
  have price := priorCircuit_eval x ch (fun s => blockBit (commonQuery B ε s)) (scalar U) H
      (fun i => variableAt (position (weightVar (k:=k) i))) (fun _ => evar.mul (scalar ((k:ℚ)⁻¹))) P g law compat nonneg
  change (priorCircuit ch _ _ H _ _).eval x + -((scalar α).mul evar).eval x=_
  rw [price]
  simp only [wg,x,eval_var,fill_position,eval_scalar,Rat.cast_natCast,Rat.cast_inv,Circuit.eval,evar,sub_eq_add_neg,div_eq_mul_inv]
  rfl

end GameUniqueness.EquilibriumCertificates.OrderedRing
