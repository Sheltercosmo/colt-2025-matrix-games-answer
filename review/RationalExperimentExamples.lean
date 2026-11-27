import MatrixGames.EquilibriumCertificates.CompileVariableBlocks
import MatrixGames.EquilibriumCertificates.FinitePriorPriceCircuit
import MatrixGames.EquilibriumCertificates.RationalExperimentEvaluation
open GameUniqueness.EquilibriumCertificates.FiniteExperiment

private def binaryObservation (noise fee : ℚ) (h : 0≤noise) (h' : noise≤1) :
    RationalExperiment Bool Unit Bool Bool Bool where
  observation i _ y := if i=y then 1-noise else noise
  nonnegative i _ y := by split <;> linarith
  normalized i _ := by cases i <;> simp [Fintype.sum_bool]
  queryCharge _ _ := fee
  reportCharge i x := if x=i then 0 else 1
  finalCharge i z := if z=i then 0 else 1

private def budget (n : ℕ) (noise fee : ℚ) (h : 0≤noise) (h' : noise≤1) :=
  (binaryObservation noise fee h h').evaluate n fun _ => 1/2

#guard budget 0 0 (1/8) (by norm_num) (by norm_num) == 1/2
#guard budget 1 0 (1/8) (by norm_num) (by norm_num) == 1/8
#guard budget 1 (1/4) (1/8) (by norm_num) (by norm_num) == 3/8
#guard budget 2 0 (1/8) (by norm_num) (by norm_num) == 1/8
#guard budget 2 (1/2) 0 (by norm_num) (by norm_num) == 1/2
#eval [budget 0 0 (1/8) (by norm_num) (by norm_num),budget 1 0 (1/8) (by norm_num) (by norm_num),
  budget 1 (1/4) (1/8) (by norm_num) (by norm_num),budget 2 0 (1/8) (by norm_num) (by norm_num),
  budget 2 (1/2) 0 (by norm_num) (by norm_num)]

/-! Executable tests of the real quantifier-elimination backend and rational sentence compiler. -/
open LeanEval.ProgramVerification.RealClosedFieldQE
open GameUniqueness.EquilibriumCertificates
open RealElimination

private def square (x : Term) : Term := .mul x x
#guard decideFormula (.ex (.eq (square (.var 0)) (.const 2)))
#guard !decideFormula (.ex (.eq (square (.var 0)) (.const (-1))))
#guard decideFormula (.all (.not (.lt (square (.var 0)) (.const 0))))
#guard decideFormula (.all (.ex (.eq (square (.var 0)) (.const 2))))

private def lowerSquare (x : ℚ) : OrderedRing.Sentence :=
  let v : OrderedRing.Term (Fin 0 ⊕ Fin 1) := .var (.inr 0)
  ⟨0,1,.le (.rational x) (.mul v v)⟩

#guard solveSentence (lowerSquare (-1/2))
#guard !solveSentence (lowerSquare (1/2))

/-! Rational ordering, empty blocks, translated roots, and dependent witnesses. -/

#guard !decideBlocks (.atom (.le (.rational (-2/7)) (.rational (-1/3))))
#guard decideBlocks (.all Empty (.ex Empty (.atom (.le (.rational (-3/4)) (.rational (-3/4))))))
#guard decideFormula (.ex (.eq (.var 0) (.const (-19))))
#guard decideFormula (.ex (.eq (square (.add (.var 0) (.const 1))) (.const 0)))

private def dependsOnInput : OrderedRing.BlockFormula Empty :=
  .all Unit (.ex Unit (.atom (.le (.add (.var (.inr (.inl ()))) (.rational (5/7)))
    (.var (.inl ()))) ))

private def oneWitnessForAll : OrderedRing.BlockFormula Empty :=
  .ex Unit (.all Unit (.atom (.le (.add (.var (.inl ())) (.rational (5/7)))
    (.var (.inr (.inl ()))))))

example : decideBlocks dependsOnInput=true := by
  apply (decideBlocks_iff _).2
  intro x
  exact ⟨fun _ => x ()+((5/7:ℚ):ℝ),le_rfl⟩

example : decideBlocks oneWitnessForAll=false := by
  cases h : decideBlocks oneWitnessForAll
  · rfl
  exfalso
  obtain ⟨y,allx⟩ := (decideBlocks_iff _).1 h
  have bad := allx (fun _ => y ())
  change y ()+((5/7:ℚ):ℝ)≤y () at bad
  norm_num at bad

-- Setting the free coefficient a to zero in a*x²+x=1 leaves a linear root.
example : decideFormula (.ex (.eq (.add (.mul (.var 1) (square (.var 0))) (.var 0)) (.const 1)))=true := by
  apply (decideFormula_correct _).2
  intro no
  exact no 1 (by norm_num [Formula.Holds,Term.eval,cons,square])

namespace PriorRegression
open OrderedRing

private def termValue : OrderedRing.Term Empty → ℚ
  | .rational q => q
  | .var i => i.elim
  | .add x y => termValue x + termValue y
  | .mul x y => termValue x * termValue y
  | .neg x => -termValue x

private def circuitValue : Circuit Empty → ℚ
  | .input t => termValue t
  | .add x y => circuitValue x + circuitValue y
  | .mul x y => circuitValue x * circuitValue y
  | .neg x => -circuitValue x
  | .nonpos x => if circuitValue x ≤ 0 then 1 else 0

private theorem termValue_correct (t : OrderedRing.Term Empty) :
    (termValue t : ℝ) = t.eval Empty.elim := by
  induction t with
  | var i => exact i.elim
  | _ => simp_all [termValue,OrderedRing.Term.eval]

private theorem circuitValue_correct (t : Circuit Empty) :
    (circuitValue t : ℝ) = t.eval Empty.elim := by
  induction t with
  | nonpos a ih =>
    have sign : circuitValue a ≤ 0 ↔ a.eval Empty.elim ≤ 0 := by rw [← ih]; exact_mod_cast Iff.rfl
    simp only [circuitValue,Circuit.eval,apply_ite Rat.cast,sign,Rat.cast_one,Rat.cast_zero]
  | _ => simp_all [circuitValue,Circuit.eval,termValue_correct]

-- The two alternatives emit opposite bits. The single target overflows with probability 1/4.
private def observations (i : Unit ⊕ Bool) (_ : Unit) (y : Option Bool) : Circuit Empty :=
  scalar <| match i,y with
    | .inl _,none => 1/4
    | .inl _,some _ => 3/8
    | .inr b,some b' => if b=b' then 1 else 0
    | .inr _,none => 0

private def price (shared : Bool) (fallback : ℚ) (h : ℕ) : ℚ :=
  circuitValue (priorCircuit observations (fun s => scalar (if shared || s.card≤1 then 1 else 0))
    (scalar fallback) h (fun _ => scalar 1) (fun _ => scalar 3))

-- Without a shared report, a direct choice loses 3. One query costs 1+4/4=2.
#guard price false 4 0 == 3
#guard price false 4 1 == 2
#guard price false (3/2) 0 == 3/2
#guard price true 4 1 == 0

end PriorRegression
