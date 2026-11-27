import MatrixGames.EquilibriumCertificates.AtomicChannelCircuit

/-! The finite optimization as a closed existential-universal ordered-ring sentence. -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment AdaptiveExperiment.FiniteChannel ReportLottery MeasureTheory
open scoped BigOperators

/-- Finite quantifier blocks in standard numerical variable order, followed by
a Boolean combination of weak polynomial inequalities over the rationals. -/
structure Sentence where
  existential : ℕ
  universal : ℕ
  body : Formula (Fin existential ⊕ Fin universal)
deriving Repr

def Sentence.TrueInReal (S : Sentence) :=
  ∃ e : Fin S.existential → ℝ, ∀ a : Fin S.universal → ℝ, S.body.holds (Sum.elim e a)

variable {I J Y : Type*} [Fintype I] [Encodable I] [Fintype J] [Encodable J] [Fintype Y] [Encodable Y]
variable {n m : ℕ}

abbrev Parameters (n m : ℕ) (Y : Type*) (N H : ℕ) := Variables (Cell n m) Y n m N H
abbrev Letters (n m : ℕ) (Y : Type*) [Fintype Y] (N H : ℕ) :=
  Fin (Fintype.card (Parameters n m Y N H)) ⊕ Fin (Fintype.card (Cell n m))

def lookupPolicy {N H : ℕ} (v : Parameters n m Y N H) : Circuit (Letters n m Y N H) :=
  variableAt (.inl (Encodable.fintypeEquivFin v))
def lookupBoard (Y : Type*) [Fintype Y] (N H : ℕ) (i : Fin n) (j : Fin m) : Circuit (Letters n m Y N H) :=
  variableAt (.inr (Encodable.fintypeEquivFin (i,j)))

def weights {V : Type*} (D : Channels I J Y n m) (j : J) (A : Fin n→Fin m→Circuit V)
    (H : ℕ) (s : Slots n m H) := channelCircuit D j s.2 (A s.2.1 s.2.2)

def query (D : Channels I J Y n m) (N H : ℕ) (A : Fin n→Fin m→ℚ) (ε δ U c : ℚ) : Sentence :=
  let vars := lookupPolicy (n:=n) (m:=m) (Y:=Y) (N:=N) (H:=H)
  let B := lookupBoard (n:=n) (m:=m) Y N H
  let A₀ := fun i j => scalar (V:=Letters n m Y N H) (A i j)
  ⟨_,_,.conj (wellFormed vars) (allOf ((enumeration J).map fun j =>
    .conj (compare (costCircuit (scalar ε) U vars (weights D j A₀ H)) (scalar c))
      (compare (riskCircuit (scalar ε) (.failure B) vars (weights D j B H)) (scalar δ))))⟩

variable [MeasurableSpace Y] [MeasurableSingletonClass (Option Y)]

noncomputable def observations (D : Channels I J Y n m) (j : J) (A : Fin n→Fin m→ℝ)
    (H : ℕ) (s : Slots n m H) := channelLaw D j s.2 (A s.2.1 s.2.2)

def acceptable {N H : ℕ} (D : Channels I J Y n m) (T : Public (Cell n m) Y n m N H)
    (A : Fin n→Fin m→ℚ) (ε δ U c : ℚ) (B : Fin n→Fin m→ℝ) := ∀ j : J,
  observableCost T (observations D j (fun i k => (A i k:ℝ)) H) ε U ≤ c ∧
  observableRisk T (observations D j B H) (.failure B) ε ≤ δ

private theorem matrix_iff {N H : ℕ} (D : Channels I J Y n m) (hd : D.Valid)
    (A : Fin n→Fin m→ℚ) (ε δ U c : ℚ) (T : Public (Cell n m) Y n m N H)
    (x : Letters n m Y N H → ℝ) (B : Fin n→Fin m→ℝ)
    (hp : ∀ v,(lookupPolicy v).eval x=coordinates T v)
    (hb : ∀ i j,(lookupBoard Y N H i j).eval x = B i j) :
    (query D N H A ε δ U c).body.holds x ↔ acceptable D T A ε δ U c B := by
  have val : valid (fun v => (lookupPolicy v).eval x) := by
    have e := funext hp
    rw [e]
    exact valid_coordinates T
  let A₀ := fun i j => scalar (V:=Letters n m Y N H) (A i j)
  let B₀ := lookupBoard (n:=n) (m:=m) Y N H
  have ce (j : J) : (costCircuit (scalar ε) U lookupPolicy (weights D j A₀ H)).eval x =
      observableCost T (observations D j (fun i k => (A i k:ℝ)) H) ε U :=
    eval_costCircuit x _ U T _ _ _ hp (fun i y => eval_channelCircuit D hd j i.2 _ x y)
  have bb : readProbe x (.failure B₀) = .failure B := by
    change Probe.failure (fun i k => (B₀ i k).eval x) = _
    exact congrArg Probe.failure (funext fun i => funext (hb i))
  have re (j : J) : (riskCircuit (scalar ε) (.failure B₀) lookupPolicy (weights D j B₀ H)).eval x =
      observableRisk T (observations D j B H) (.failure B) ε := by
    rw [eval_riskCircuit x _ _ T _ _ (observations D j B H) hp,bb,eval_scalar]
    intro i y
    exact (eval_channelCircuit D hd j i.2 _ x y).trans (by rw [show (B₀ i.2.1 i.2.2).eval x=_ from hb _ _]; rfl)
  simp only [query,Formula.holds,wellFormed_holds,val,true_and,allOf_holds,List.forall_mem_map,
    mem_enumeration,true_implies,compare_holds,eval_scalar,acceptable]
  exact forall_congr' fun j => and_congr (by rw [ce j]) (by rw [re j])

/-- Exact equivalence to a finite public learner's cost at the named board and
its direct-error guarantee on every real alternative and every noise configuration. -/
theorem feasibility_iff (D : Channels I J Y n m) (hd : D.Valid) (N H : ℕ)
    (A : Fin n→Fin m→ℚ) (ε δ U c : ℚ) :
    (query D N H A ε δ U c).TrueInReal ↔
    ∃ T : Public (Cell n m) Y n m N H, ∀ B : Fin n→Fin m→ℝ, acceptable D T A ε δ U c B := by
  let ep := Encodable.fintypeEquivFin (α:=Parameters n m Y N H)
  let eb := Encodable.fintypeEquivFin (α:=Cell n m)
  constructor
  · rintro ⟨e,he⟩
    let θ (i : Parameters n m Y N H) := e (ep i)
    have validθ : valid θ := (wellFormed_holds (lookupPolicy (Y:=Y) (N:=N) (H:=H))
      (Sum.elim e (fun _ => 0))).mp ((he (fun _ => 0)).1)
    let T := decode θ validθ
    refine ⟨T,fun B => ?_⟩
    let b (j : Fin (Fintype.card (Cell n m))) := B (eb.symm j).1 (eb.symm j).2
    apply (matrix_iff D hd A ε δ U c T (Sum.elim e b) B ?_ ?_).mp (he b)
    · intro v
      change θ v=coordinates (decode θ validθ) v
      rw [coordinates_decode]
    · intro i j; change b (eb (i,j))=B i j; simp [b]
  · rintro ⟨T,good⟩
    let e (i : Fin (Fintype.card (Parameters n m Y N H))) := coordinates T (ep.symm i)
    refine ⟨e,fun a => ?_⟩
    let B (i : Fin n) (j : Fin m) := a (eb (i,j))
    apply (matrix_iff D hd A ε δ U c T (Sum.elim e a) B ?_ ?_).mpr (good B)
    · intro v; change e (ep v)=_; simp [e]
    · intro i j; rfl

end GameUniqueness.EquilibriumCertificates.OrderedRing
