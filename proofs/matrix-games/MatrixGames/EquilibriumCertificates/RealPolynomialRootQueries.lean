import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Sign
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-
Copyright 2026 Astrio Labs and Lean FRO, LLC.
Licensed under the Apache License, Version 2.0.

Adapted from the real closed field quantifier-elimination submission of
Forall (Astrio), with benchmark syntax from leanprover/lean-eval.
This Lean 4.19 port retains the mathematical root-index and stationary-point
arguments used by the executable elimination procedure. Source revisions,
notices and the porting changes are recorded under proofs/third-party/real-root-queries.
-/

namespace LeanEval
namespace ProgramVerification
namespace RealClosedFieldQE

/-! ## Syntax -/

/-- Terms in the language of ordered rings, with de Bruijn variables. -/
inductive Term where
  | var : Nat → Term
  | const : Int → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | neg : Term → Term
  deriving DecidableEq, Repr, Inhabited

/--
Formulas in the language of ordered rings. The connectives are the minimal set
`⊥`, `→`, `∀`; the usual derived connectives are provided as abbreviations below.
-/
inductive Formula where
  | lt : Term → Term → Formula
  | eq : Term → Term → Formula
  /-- Falsity. -/
  | fals : Formula
  | imp : Formula → Formula → Formula
  /-- Universal quantification; binds de Bruijn index `0` in the body. -/
  | all : Formula → Formula
  deriving DecidableEq, Repr, Inhabited

namespace Formula

/-- Negation. -/
def not (φ : Formula) : Formula := .imp φ .fals

/-- Existential quantification; binds de Bruijn index `0` in the body. -/
def ex (φ : Formula) : Formula := φ.not.all.not

/-!
Under the classical logic available in this problem, these derived connectives have their
usual semantics under `Formula.Holds`.
-/

end Formula

/-! ## Semantics -/

/-- Extend an environment, binding de Bruijn index `0` to `x`. -/
def cons (x : ℝ) (env : Nat → ℝ) : Nat → ℝ
  | 0 => x
  | i + 1 => env i

/-- Interpretation of a term in `ℝ`. -/
def Term.eval (env : Nat → ℝ) : Term → ℝ
  | .var i => env i
  | .const k => (k : ℝ)
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .neg a => -a.eval env

/-- Satisfaction of a formula in `ℝ` under an environment. -/
def Formula.Holds (env : Nat → ℝ) : Formula → Prop
  | .lt a b => a.eval env < b.eval env
  | .eq a b => a.eval env = b.eval env
  | .fals => False
  | .imp φ ψ => φ.Holds env → ψ.Holds env
  | .all φ => ∀ x : ℝ, φ.Holds (cons x env)

/-- A formula is quantifier free if it contains no `Formula.all`. -/
def Formula.IsQF : Formula → Prop
  | .lt _ _ => True
  | .eq _ _ => True
  | .fals => True
  | .imp φ ψ => φ.IsQF ∧ ψ.IsQF
  | .all _ => False

end RealClosedFieldQE
end ProgramVerification
end LeanEval

namespace Submission.Helpers

def weight₀ (s : SignType) : ℚ := if s = 0 then 1 else 0

def weight₁ (s : SignType) : ℚ := (s : ℚ) / 2

def weight₂ (s : SignType) : ℚ := if s = 0 then -1 else 1 / 2

/-- Interpolation of a sign indicator on the three-point set `{-1, 0, 1}`. -/
theorem sign_indicator (s t : SignType) :
    (if t = s then (1 : ℚ) else 0) =
      weight₀ s + weight₁ s * (t : ℚ) + weight₂ s * (t : ℚ) ^ 2 := by
  have hz : (-1 : SignType) ≠ 0 := fun h => by cases h
  cases s <;> cases t <;> norm_num [weight₀, weight₁, weight₂, hz, Ne.symm hz]

theorem weighted_sign_indicator (s t : SignType) (z : ℚ) :
    (if t = s then z else 0) =
      weight₀ s * z + weight₁ s * (z * (t : ℚ)) + weight₂ s * (z * (t : ℚ) ^ 2) := by
  calc
    _ = (if t = s then (1 : ℚ) else 0) * z := by split_ifs <;> simp
    _ = _ := by rw [sign_indicator]; ring

end Submission.Helpers

namespace Submission.Helpers

open scoped Polynomial
open Polynomial

/-- The first nonzero Taylor coefficient at a point. It is zero for the zero polynomial. -/
noncomputable def localCoeff (p : ℝ[X]) (a : ℝ) : ℝ :=
  (p.comp (X + C a)).trailingCoeff

theorem localCoeff_eq_coeff (p : ℝ[X]) (a : ℝ) :
    localCoeff p a = (p.comp (X + C a)).coeff (p.rootMultiplicity a) := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  rfl

theorem localCoeff_eq_div (p : ℝ[X]) (a : ℝ) :
    localCoeff p a = (p /ₘ (X - C a) ^ p.rootMultiplicity a).eval a :=
  eval_divByMonic_eq_trailingCoeff_comp.symm

@[simp] theorem localCoeff_zero (a : ℝ) : localCoeff 0 a = 0 := by
  simp [localCoeff]

theorem localCoeff_ne_zero {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) : localCoeff p a ≠ 0 := by
  rw [localCoeff_eq_div]
  exact eval_divByMonic_pow_rootMultiplicity_ne_zero a hp

theorem localCoeff_mul (p q : ℝ[X]) (a : ℝ) :
    localCoeff (p * q) a = localCoeff p a * localCoeff q a := by
  simp only [localCoeff, mul_comp, trailingCoeff_mul]

@[simp] theorem localCoeff_C (c a : ℝ) : localCoeff (C c) a = c := by
  simp [localCoeff, trailingCoeff]

noncomputable def localCoeffHom (a : ℝ) : ℝ[X] →*₀ ℝ where
  toFun p := localCoeff p a
  map_zero' := localCoeff_zero a
  map_one' := by simp [localCoeff, trailingCoeff]
  map_mul' p q := localCoeff_mul p q a

theorem localCoeff_pow (p : ℝ[X]) (n : ℕ) (a : ℝ) :
    localCoeff (p ^ n) a = localCoeff p a ^ n := (localCoeffHom a).map_pow p n

theorem localCoeff_prod {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (a : ℝ) :
    localCoeff (∏ i ∈ s, p i) a = ∏ i ∈ s, localCoeff (p i) a :=
  map_prod (localCoeffHom a) p s

theorem localCoeff_of_eval_ne_zero {p : ℝ[X]} {a : ℝ} (ha : p.eval a ≠ 0) :
    localCoeff p a = p.eval a := by
  rw [localCoeff_eq_div, rootMultiplicity_eq_zero ha, pow_zero, divByMonic_one]

theorem localCoeff_derivative {p : ℝ[X]} (hp : p ≠ 0) {a : ℝ} (ha : p.IsRoot a) :
    localCoeff p.derivative a = (p.rootMultiplicity a : ℝ) * localCoeff p a := by
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  have hc : p.derivative.comp (X + C a) = (p.comp (X + C a)).derivative := by
    simp [derivative_comp]
  rw [localCoeff_eq_coeff, derivative_rootMultiplicity_of_root ha, hc, coeff_derivative,
    Nat.sub_add_cancel hm, ← localCoeff_eq_coeff]
  have hcast : ((p.rootMultiplicity a - 1 : ℕ) : ℝ) + 1 = (p.rootMultiplicity a : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hm
  rw [hcast]
  ring

/-- A local Cauchy index. A pole contributes its sign when its order is odd. -/
noncomputable def localIndex (p q : ℝ[X]) (a : ℝ) : ℚ :=
  if q.rootMultiplicity a < p.rootMultiplicity a ∧
      Odd (p.rootMultiplicity a + q.rootMultiplicity a) then
    (SignType.sign (localCoeff p a * localCoeff q a) : ℚ)
  else 0

@[simp] theorem localIndex_zero_left (q : ℝ[X]) (a : ℝ) : localIndex 0 q a = 0 := by
  simp [localIndex]

@[simp] theorem localIndex_zero_right (p : ℝ[X]) (a : ℝ) : localIndex p 0 a = 0 := by
  simp [localIndex]

/-- The logarithmic derivative has one signed contribution at every distinct root. -/
theorem localIndex_derivative_mul {p : ℝ[X]} (hp : p ≠ 0) (q : ℝ[X])
    {a : ℝ} (ha : p.IsRoot a) :
    localIndex p (p.derivative * q) a = (SignType.sign (q.eval a) : ℚ) := by
  have hm : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).mpr ha
  have hlc : localCoeff p a ≠ 0 := localCoeff_ne_zero hp a
  have hd : p.derivative ≠ 0 := by
    intro hz
    have hh := localCoeff_derivative hp ha
    rw [hz, localCoeff_zero] at hh
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hlc hh.symm
  by_cases hq : q = 0
  · simp [hq]
  have hmprod : (p.derivative * q).rootMultiplicity a =
      p.rootMultiplicity a - 1 + q.rootMultiplicity a := by
    rw [rootMultiplicity_mul (mul_ne_zero hd hq), derivative_rootMultiplicity_of_root ha]
  by_cases hqa : q.eval a = 0
  · have hmq : 0 < q.rootMultiplicity a := (rootMultiplicity_pos hq).mpr hqa
    simp [localIndex, hmprod, show ¬ (p.rootMultiplicity a - 1 + q.rootMultiplicity a <
      p.rootMultiplicity a) by omega, hqa]
  · have hmq : q.rootMultiplicity a = 0 := rootMultiplicity_eq_zero hqa
    have hlt : p.rootMultiplicity a - 1 < p.rootMultiplicity a := by omega
    have hodd : Odd (p.rootMultiplicity a + (p.rootMultiplicity a - 1)) := by
      refine ⟨p.rootMultiplicity a - 1, ?_⟩
      omega
    rw [localIndex, hmprod, hmq, add_zero, if_pos ⟨hlt, hodd⟩,
      localCoeff_mul, localCoeff_derivative hp ha, localCoeff_of_eval_ne_zero hqa]
    have hpos : 0 < (p.rootMultiplicity a : ℝ) * localCoeff p a ^ 2 :=
      mul_pos (Nat.cast_pos.mpr hm) (sq_pos_of_ne_zero hlc)
    rw [show localCoeff p a * ((p.rootMultiplicity a : ℝ) * localCoeff p a * q.eval a) =
        ((p.rootMultiplicity a : ℝ) * localCoeff p a ^ 2) * q.eval a by ring,
      sign_mul, sign_pos hpos, one_mul]

/-- Sum of local pole contributions over the real roots of the denominator. -/
noncomputable def cauchyIndex (p q : ℝ[X]) : ℚ :=
  ∑ a ∈ p.roots.toFinset, localIndex p q a

theorem localData_add_of_order_lt {p q : ℝ[X]} (hp : p ≠ 0) (a : ℝ)
    (h : p.rootMultiplicity a < q.rootMultiplicity a) :
    (p + q).rootMultiplicity a = p.rootMultiplicity a ∧
      localCoeff (p + q) a = localCoeff p a := by
  have hqcoeff : (q.comp (X + C a)).coeff (p.rootMultiplicity a) = 0 := by
    apply coeff_eq_zero_of_lt_natTrailingDegree
    rwa [← rootMultiplicity_eq_natTrailingDegree]
  have hcoeff : ((p + q).comp (X + C a)).coeff (p.rootMultiplicity a) = localCoeff p a := by
    simp only [add_comp, coeff_add, hqcoeff, add_zero, ← localCoeff_eq_coeff]
  have hn : ((p + q).comp (X + C a)).coeff (p.rootMultiplicity a) ≠ 0 := by
    rw [hcoeff]
    exact localCoeff_ne_zero hp a
  have hpq : p + q ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hupper : (p + q).rootMultiplicity a ≤ p.rootMultiplicity a := by
    rw [rootMultiplicity_eq_natTrailingDegree]
    exact natTrailingDegree_le_of_ne_zero hn
  have hlower : p.rootMultiplicity a ≤ (p + q).rootMultiplicity a := by
    simpa only [min_eq_left h.le] using rootMultiplicity_add a hpq
  have hm := le_antisymm hupper hlower
  exact ⟨hm, by rw [localCoeff_eq_coeff, hm, hcoeff]⟩

theorem localIndex_mul_right (p r : ℝ[X]) (a : ℝ) : localIndex p (p * r) a = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hr : r = 0
  · simp [hr]
  have hm := rootMultiplicity_mul (mul_ne_zero hp hr) (x := a)
  simp [localIndex, hm, show ¬ (p.rootMultiplicity a + r.rootMultiplicity a <
    p.rootMultiplicity a) by omega]

/-- Adding a polynomial to a rational function does not change its local pole contribution. -/
theorem localIndex_add_mul (p q r : ℝ[X]) (a : ℝ) :
    localIndex p (q + p * r) a = localIndex p q a := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hr : r = 0
  · simp [hr]
  by_cases hq : q = 0
  · simp [hq, localIndex_mul_right]
  have hm := rootMultiplicity_mul (mul_ne_zero hp hr) (x := a)
  by_cases hlt : q.rootMultiplicity a < p.rootMultiplicity a
  · have hlt' : q.rootMultiplicity a < (p * r).rootMultiplicity a := by
      rw [hm]
      omega
    obtain ⟨ho, hc⟩ := localData_add_of_order_lt hq a hlt'
    simp only [localIndex, ho, hc]
  · have hge : p.rootMultiplicity a ≤ q.rootMultiplicity a := Nat.le_of_not_gt hlt
    by_cases hsum : q + p * r = 0
    · simp [hsum, localIndex, show ¬ (q.rootMultiplicity a < p.rootMultiplicity a) from hlt]
    · have hnew : p.rootMultiplicity a ≤ (q + p * r).rootMultiplicity a := by
        apply le_trans (le_min hge ?_) (rootMultiplicity_add a hsum)
        rw [hm]
        omega
      simp [localIndex, hlt, not_lt.mpr hnew]

/-- Euclidean remainders preserve the Cauchy index with a fixed denominator. -/
theorem cauchyIndex_mod (p q : ℝ[X]) : cauchyIndex p (q % p) = cauchyIndex p q := by
  classical
  apply Finset.sum_congr rfl
  intro a _
  have h := localIndex_add_mul p (q % p) (q / p) a
  simpa only [EuclideanDomain.mod_add_div] using h.symm

theorem localIndex_C_mul_pos (p q : ℝ[X]) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    localIndex p (C c * q) a = localIndex p q a := by
  by_cases hq : q = 0
  · simp [hq]
  have hm : (C c * q).rootMultiplicity a = q.rootMultiplicity a := by
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc.ne') hq), rootMultiplicity_C,
      zero_add]
  simp only [localIndex, hm]
  split_ifs
  · rw [localCoeff_mul, localCoeff_C,
      mul_left_comm (localCoeff p a) c (localCoeff q a), sign_mul, sign_pos hc, one_mul]
  · rfl

theorem cauchyIndex_C_mul_pos (p q : ℝ[X]) {c : ℝ} (hc : 0 < c) :
    cauchyIndex p (C c * q) = cauchyIndex p q :=
  Finset.sum_congr rfl (fun a _ => localIndex_C_mul_pos p q hc a)

theorem cauchyIndex_add_mul (p q r : ℝ[X]) :
    cauchyIndex p (q + p * r) = cauchyIndex p q :=
  Finset.sum_congr rfl (fun a _ => localIndex_add_mul p q r a)

theorem cauchyIndex_of_natDegree_zero {p : ℝ[X]} (hp : p.natDegree = 0) (q : ℝ[X]) :
    cauchyIndex p q = 0 := by
  rw [eq_C_of_natDegree_eq_zero hp]
  simp [cauchyIndex]

/-- Half the change of sign of a polynomial across a real root. -/
noncomputable def polyJump (p : ℝ[X]) (a : ℝ) : ℚ :=
  if Odd (p.rootMultiplicity a) then (SignType.sign (localCoeff p a) : ℚ) else 0

theorem localIndex_reciprocal (p q : ℝ[X]) (a : ℝ) :
    localIndex p q a + localIndex q p a = polyJump (p * q) a := by
  by_cases hp : p = 0
  · simp [hp, polyJump]
  by_cases hq : q = 0
  · simp [hq, polyJump]
  rw [polyJump, rootMultiplicity_mul (mul_ne_zero hp hq), localCoeff_mul]
  rcases lt_trichotomy (p.rootMultiplicity a) (q.rootMultiplicity a) with hlt | heq | hgt
  · simp [localIndex, hlt, hlt.asymm, Nat.add_comm, mul_comm]
  · have he : ¬ Odd (q.rootMultiplicity a + q.rootMultiplicity a) :=
      Nat.not_odd_iff_even.mpr ⟨_, rfl⟩
    simp [localIndex, heq, he]
  · simp [localIndex, hgt, hgt.asymm]

noncomputable def polyJumpSum (p : ℝ[X]) : ℚ := ∑ a ∈ p.roots.toFinset, polyJump p a

/-- Reciprocity reduces the two Cauchy indices to the total sign change of a polynomial. -/
theorem cauchyIndex_reciprocal (p q : ℝ[X]) :
    cauchyIndex p q + cauchyIndex q p = polyJumpSum (p * q) := by
  classical
  by_cases hp : p = 0
  · simp [hp, cauchyIndex, polyJumpSum]
  by_cases hq : q = 0
  · simp [hq, cauchyIndex, polyJumpSum]
  have hpq := mul_ne_zero hp hq
  have hs₁ : p.roots.toFinset ⊆ (p * q).roots.toFinset := by
    rw [roots_mul hpq, Multiset.toFinset_add]
    exact Finset.subset_union_left
  have hs₂ : q.roots.toFinset ⊆ (p * q).roots.toFinset := by
    rw [roots_mul hpq, Multiset.toFinset_add]
    exact Finset.subset_union_right
  have hsum₁ : cauchyIndex p q = ∑ a ∈ (p * q).roots.toFinset, localIndex p q a := by
    apply Finset.sum_subset hs₁
    intro a _ ha
    have hn : ¬ p.IsRoot a := fun h => ha (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))
    simp [localIndex, rootMultiplicity_eq_zero hn]
  have hsum₂ : cauchyIndex q p = ∑ a ∈ (p * q).roots.toFinset, localIndex q p a := by
    apply Finset.sum_subset hs₂
    intro a _ ha
    have hn : ¬ q.IsRoot a := fun h => ha (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h))
    simp [localIndex, rootMultiplicity_eq_zero hn]
  rw [hsum₁, hsum₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => localIndex_reciprocal p q a)

end Submission.Helpers

namespace Submission.Helpers

open scoped Polynomial
open Polynomial

noncomputable def orderSign (a b : ℝ) : ℚ := if a < b then -1 else 1

noncomputable def orderSignSum (s : Finset ℝ) : ℚ :=
  ∑ a ∈ s, ∏ b ∈ s, orderSign a b

/-- Alternating signs of a finite ordered set telescope to its parity. -/
theorem orderSignSum_eq (s : Finset ℝ) :
    orderSignSum s = if Odd s.card then 1 else 0 := by
  classical
  induction s using Finset.induction_on_max with
  | h0 => simp [orderSignSum]
  | step a s hlt ih =>
    have ha : a ∉ s := fun h => (hlt a h).false
    have htop : (∏ b ∈ s, orderSign a b) = 1 := by
      apply Finset.prod_eq_one
      intro b hb
      exact if_neg (hlt b hb).asymm
    have hrest : (∑ b ∈ s, orderSign b a * ∏ c ∈ s, orderSign b c) =
        -orderSignSum s := by
      rw [orderSignSum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      simp only [orderSign, if_pos (hlt b hb), neg_one_mul]
    have hrec : orderSignSum (insert a s) = 1 - orderSignSum s := by
      simp only [orderSignSum, Finset.sum_insert ha, Finset.prod_insert ha]
      rw [show orderSign a a = 1 by simp [orderSign], one_mul, htop, hrest]
      simp only [sub_eq_add_neg, orderSignSum]
    rw [hrec, ih, Finset.card_insert_of_not_mem ha]
    have hpar : Odd (s.card + 1) ↔ ¬ Odd s.card := by
      simp only [Nat.odd_iff]
      omega
    simp only [hpar]
    by_cases h : Odd s.card <;> simp [h]

private theorem pos_no_root {p : ℝ[X]} (h : ∀ y : ℝ, ¬p.IsRoot y) (hp : 0<p.leadingCoeff) (x : ℝ) : 0<p.eval x := by
  by_cases deg : 0<p.degree
  · obtain ⟨z,hz⟩ := Filter.Eventually.exists_forall_of_atTop ((p.tendsto_atTop_of_leadingCoeff_nonneg deg hp.le).eventually_gt_atTop 0)
    let w := max x z
    have xw : x≤w := le_max_left ..
    have pos := hz w (le_max_right ..)
    by_contra! low
    obtain ⟨y,_,hy⟩ := intermediate_value_Icc xw p.continuous.continuousOn (show 0∈Set.Icc (p.eval x) (p.eval w) from ⟨low,pos.le⟩)
    exact h y hy
  · have e := eq_C_of_degree_le_zero (le_of_not_gt deg)
    have ep := congrArg Polynomial.leadingCoeff e
    rw [e,eval_C]
    rw [leadingCoeff_C] at ep
    exact ep ▸ hp

theorem sign_eval_of_roots_empty {p : ℝ[X]} (hp : p ≠ 0) (hr : p.roots = 0) (x : ℝ) :
    SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  have h (y) : ¬p.IsRoot y := by intro r; have := (mem_roots hp).mpr r; simpa [hr] using this
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hn|hpos
  · have no (y) : ¬(-p).IsRoot y := by simpa [Polynomial.IsRoot] using h y
    have pp : 0<(-p).leadingCoeff := by simpa using hn
    have ne : p.eval x<0 := by simpa using pos_no_root no pp x
    rw [sign_neg ne,sign_neg hn]
  · rw [sign_pos (pos_no_root h hpos x),sign_pos hpos]

theorem even_natDegree_of_roots_empty {p : ℝ[X]} (hp : p ≠ 0) (hr : p.roots = 0) :
    Even p.natDegree := by
  by_contra he
  have odd := Nat.not_even_iff_odd.mp he
  let q := p.comp (-X)
  have lq : q.leadingCoeff = -p.leadingCoeff := by
    dsimp [q]
    rw [leadingCoeff_comp (by simp)]
    simp [odd.neg_one_pow]
  have qn : q≠0 := fun e => (leadingCoeff_ne_zero.mpr hp) (by simpa [e] using lq.symm)
  have rq : q.roots=0 := by
    apply Multiset.eq_zero_of_forall_not_mem
    intro y hy
    have r := (mem_roots qn).mp hy
    have pr : p.IsRoot (-y) := by simpa [q,Polynomial.IsRoot] using r
    have := (mem_roots hp).mpr pr
    simpa [hr] using this
  have s := sign_eval_of_roots_empty hp hr 0
  have sq := sign_eval_of_roots_empty qn rq 0
  rw [lq] at sq
  simp [q] at sq
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hn|hn
  · rw [sign_neg hn] at s
    simp [sign_neg hn,sign_pos (neg_pos.mpr hn),s] at sq
  · rw [sign_pos hn] at s
    simp [sign_pos hn,sign_neg (neg_neg_of_pos hn),s] at sq

noncomputable def activeRoots (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset.filter (fun a => Odd (p.rootMultiplicity a))

theorem sign_localCoeff_linear (a b : ℝ) :
    SignType.sign (localCoeff (X - C b) a) = if a < b then -1 else 1 := by
  by_cases he : a = b
  · subst b
    simp [localCoeff, sub_comp, trailingCoeff, natTrailingDegree_X]
  have hn : (X - C b : ℝ[X]).eval a ≠ 0 := by simpa using sub_ne_zero.mpr he
  rw [localCoeff_of_eval_ne_zero hn]
  simp only [eval_sub, eval_X, eval_C]
  rcases lt_or_gt_of_ne he with hlt | hgt
  · rw [if_pos hlt, sign_neg (sub_neg.mpr hlt)]
  · rw [if_neg hgt.asymm, sign_pos (sub_pos.mpr hgt)]

private theorem power_odd (s : SignType) {n : ℕ} (hn : Odd n) : s ^ n = s := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_add, pow_one, pow_mul, sq]
  cases s <;> simp
private theorem power_even (s : SignType) {n : ℕ} (hn : Even n) (hs : s ≠ 0) : s ^ n = 1 := by
  cases s <;> simp_all [Even.neg_one_pow]
theorem sign_localCoeff_roots {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    SignType.sign (localCoeff p a) = SignType.sign p.leadingCoeff *
      ∏ b ∈ activeRoots p, (if a < b then (-1 : SignType) else 1) := by
  classical
  obtain ⟨r, hfac, _, hr⟩ := exists_prod_multiset_X_sub_C_mul p
  have hrne : r ≠ 0 := by
    intro hz
    exact hp (by simpa [hz] using hfac.symm)
  have hrlead : r.leadingCoeff = p.leadingCoeff := by
    have hh := congrArg leadingCoeff hfac
    simpa only [leadingCoeff_mul, (monic_multisetProd_X_sub_C p.roots).leadingCoeff, one_mul]
      using hh
  have hran : r.eval a ≠ 0 := by
    intro hz
    have hm := (mem_roots hrne).mpr hz
    simp only [hr, Multiset.not_mem_zero] at hm
  have hrlocal : SignType.sign (localCoeff r a) = SignType.sign p.leadingCoeff := by
    rw [localCoeff_of_eval_ne_zero hran, sign_eval_of_roots_empty hrne hr, hrlead]
  rw [prod_multiset_root_eq_finset_root] at hfac
  conv_lhs => rw [← hfac, localCoeff_mul, sign_mul, hrlocal]
  rw [mul_comm]
  congr 1
  rw [localCoeff_prod]
  change signHom (∏ b ∈ p.roots.toFinset, localCoeff ((X - C b) ^ p.rootMultiplicity b) a) = _
  rw [map_prod]
  change (∏ b∈p.roots.toFinset,SignType.sign (localCoeff ((X-C b)^p.rootMultiplicity b) a))=_
  simp only [localCoeff_pow, sign_pow]
  rw [activeRoots, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro b _
  by_cases ho : Odd (p.rootMultiplicity b)
  · rw [if_pos ho, power_odd _ ho, sign_localCoeff_linear]
  · rw [if_neg ho, power_even _ (Nat.not_odd_iff_even.mp ho)
      (sign_ne_zero.mpr (localCoeff_ne_zero (X_sub_C_ne_zero b) a))]

theorem odd_activeRoots_iff {p : ℝ[X]} (hp : p ≠ 0) :
    Odd (activeRoots p).card ↔ Odd p.natDegree := by
  classical
  obtain ⟨r, hfac, hdeg, hr⟩ := exists_prod_multiset_X_sub_C_mul p
  have hrne : r ≠ 0 := by
    intro hz
    exact hp (by simpa [hz] using hfac.symm)
  have hre := even_natDegree_of_roots_empty hrne hr
  have hc : (∑ a ∈ p.roots.toFinset, p.rootMultiplicity a) = p.roots.card := by
    simpa only [← count_roots] using Multiset.toFinset_sum_count_eq p.roots
  have hs : Odd p.roots.card ↔ Odd (activeRoots p).card := by
    rw [← hc]
    exact Finset.odd_sum_iff_odd_card_odd _
  apply hs.symm.trans
  rw [← hdeg, Nat.odd_add]
  simp [hre]

/-- Total sign change of a polynomial, expressed only using its degree and leading coefficient. -/
theorem polyJumpSum_eq (p : ℝ[X]) :
    polyJumpSum p = if Odd p.natDegree then (SignType.sign p.leadingCoeff : ℚ) else 0 := by
  classical
  by_cases hp : p = 0
  · simp [hp, polyJumpSum]
  have hlocal (a : ℝ) : (SignType.sign (localCoeff p a) : ℚ) =
      (SignType.sign p.leadingCoeff : ℚ) * ∏ b ∈ activeRoots p, orderSign a b := by
    rw [sign_localCoeff_roots hp a, SignType.coe_mul]
    congr 1
    change SignType.castHom (∏ b ∈ activeRoots p, if a < b then (-1 : SignType) else 1) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro b _
    by_cases hab : a < b <;> simp [orderSign, hab]
  simp only [polyJumpSum, polyJump, hlocal]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  change (SignType.sign p.leadingCoeff : ℚ) * orderSignSum (activeRoots p) = _
  rw [orderSignSum_eq]
  simp only [odd_activeRoots_iff hp]
  split_ifs <;> simp

end Submission.Helpers

namespace Submission.Helpers

open Filter Set
open scoped Topology Polynomial

/-- A positive objective vanishing on the walls of a sign region has a stationary sample
inside that region, provided the objective tends to zero at infinity. -/
theorem exists_same_sign_isLocalMax {ι : Type*} [Fintype ι]
    (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (f : ℝ → ℝ) (hf : Continuous f) (hlim : Tendsto f (cocompact ℝ) (𝓝 0))
    (hzero : ∀ y, (∃ i, g i y = 0) → f y = 0)
    (x : ℝ) (hx : ∀ i, g i x ≠ 0) (hfx : 0 < f x) :
    ∃ y, (∀ i, SignType.sign (g i y) = SignType.sign (g i x)) ∧ IsLocalMax f y := by
  let S : Set ℝ := {y | ∀ i, 0 < g i x * g i y}
  let T : Set ℝ := {y | ∀ i, 0 ≤ g i x * g i y}
  have hopen : IsOpen S := by
    rw [show S=⋂ i,{y | 0<g i x*g i y} by ext; simp [S]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_const.mul (hg i))
  have hclosed : IsClosed T := by
    rw [show T=⋂ i,{y | 0≤g i x*g i y} by ext; simp [T]]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_const.mul (hg i))
  have hxT : x ∈ T := fun i => mul_self_nonneg _
  have hevent : ∀ᶠ y in cocompact ℝ ⊓ 𝓟 T, f y ≤ f x :=
    ((hlim.eventually (gt_mem_nhds hfx)).mono (fun _ hy => hy.le)).filter_mono inf_le_left
  obtain ⟨y, hyT, hmax⟩ := hf.continuousOn.exists_isMaxOn' hclosed hxT hevent
  have hfy : 0 < f y := hfx.trans_le (hmax hxT)
  have hyS : y ∈ S := by
    intro i
    apply lt_of_le_of_ne (hyT i)
    intro heq
    have hiy : g i y = 0 := (mul_eq_zero.mp heq.symm).resolve_left (hx i)
    exact hfy.ne' (hzero y ⟨i, hiy⟩)
  refine ⟨y, ?_, hmax.isLocalMax ?_⟩
  · intro i
    rcases mul_pos_iff.mp (hyS i) with hpos | hneg
    · rw [sign_pos hpos.1, sign_pos hpos.2]
    · rw [sign_neg hneg.1, sign_neg hneg.2]
  · exact mem_of_superset (hopen.mem_nhds hyS) (fun z hz i => (hz i).le)

open Polynomial

/-- A decaying, nonnegative objective with precisely the same zeros as `p`. -/
noncomputable def normalizedSquare (p : ℝ[X]) (N : ℕ) : ℝ → ℝ :=
  fun x => p.eval x ^ 2 / (x ^ 2 + 1) ^ N

theorem continuous_normalizedSquare (p : ℝ[X]) (N : ℕ) :
    Continuous (normalizedSquare p N) := by
  exact (p.differentiable.continuous.pow 2).div
    (((continuous_id.pow 2).add continuous_const).pow N)
    (fun x => pow_ne_zero N (by positivity))

theorem normalizedSquare_pos {p : ℝ[X]} {N : ℕ} {x : ℝ} (hx : p.eval x ≠ 0) :
    0 < normalizedSquare p N x := by
  exact div_pos (sq_pos_of_ne_zero hx) (pow_pos (by positivity) _)

theorem tendsto_normalizedSquare {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree < N) : Tendsto (normalizedSquare p N) (cocompact ℝ) (𝓝 0) := by
  have hdeg : (p ^ 2).degree < ((X ^ 2 + C 1 : ℝ[X]) ^ N).degree := by
    rw [← natDegree_lt_natDegree_iff (pow_ne_zero 2 hp), natDegree_pow,
      natDegree_pow, natDegree_X_pow_add_C]
    omega
  have he : (fun x : ℝ => (p ^ 2).eval x / (((X ^ 2 + C 1 : ℝ[X]) ^ N).eval x)) =
      normalizedSquare p N := by
    funext x
    simp [normalizedSquare]
  rw [← he, cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · let P := (p^2).comp (-X)
    let Q := (((X^2+C 1:ℝ[X])^N).comp (-X))
    have nd (v : ℝ[X]) : (v.comp (-X)).degree=v.degree := by
      by_cases z : v=0
      · simp [z]
      · have vn : v.comp (-X)≠0 := by
          intro hz
          have id := congrArg (fun q : ℝ[X] => q.comp (-X)) hz
          exact z (by simpa [comp_assoc] using id)
        rw [degree_eq_natDegree vn,degree_eq_natDegree z,natDegree_comp]; simp
    have deg : P.degree < Q.degree := by simpa [P,Q,nd] using hdeg
    have lim := (P.div_tendsto_zero_of_degree_lt Q deg).comp Filter.tendsto_neg_atBot_atTop
    simpa [P,Q,Function.comp_def] using lim
  · exact (p ^ 2).div_tendsto_zero_of_degree_lt ((X ^ 2 + C 1) ^ N) hdeg

/-- The numerator of the derivative, after removing factors that are everywhere positive. -/
noncomputable def criticalPoly (p : ℝ[X]) (N : ℕ) : ℝ[X] :=
  (X ^ 2 + 1) * p.derivative - C (N : ℝ) * (X * p)

theorem coeff_criticalPoly (p : ℝ[X]) (N : ℕ) :
    (criticalPoly p N).coeff (p.natDegree + 1) =
      ((p.natDegree : ℝ) - N) * p.leadingCoeff := by
  have hz : p.derivative.coeff (p.natDegree + 1) = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  simp only [criticalPoly, add_mul, one_mul, coeff_sub, coeff_add, coeff_C_mul,
    coeff_X_mul, hz, add_zero]
  cases hn : p.natDegree with
  | zero =>
    simp [coeff_X_pow_mul', ← coeff_natDegree, hn]
  | succ n =>
    rw [show n + 1 + 1 = n + 2 by omega, coeff_X_pow_mul, coeff_derivative]
    rw [← coeff_natDegree, hn]
    push_cast
    ring

theorem criticalPoly_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree < N) : criticalPoly p N ≠ 0 := by
  intro hz
  have hcoef := coeff_criticalPoly p N
  rw [hz, coeff_zero] at hcoef
  have hn : (p.natDegree : ℝ) - N ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN.ne)
  exact mul_ne_zero hn (leadingCoeff_ne_zero.mpr hp) hcoef.symm

theorem eval_mul_criticalPoly_eq_zero {p : ℝ[X]} {N : ℕ} {x : ℝ}
    (hx : IsLocalMax (normalizedSquare p (N + 1)) x) :
    (p * criticalPoly p (N + 1)).eval x = 0 := by
  have hb : x ^ 2 + 1 ≠ 0 := by positivity
  have hb' := ((hasDerivAt_id x).pow 2).add_const (1 : ℝ)
  have hd := ((p.hasDerivAt x).pow 2).div (hb'.pow (N + 1)) (pow_ne_zero _ hb)
  have he : ((fun y : ℝ => p.eval y) ^ 2 /
      (fun y : ℝ => ((id : ℝ → ℝ) ^ 2) y + 1) ^ (N + 1)) =
        normalizedSquare p (N + 1) := by
    funext y
    simp [normalizedSquare]
  change HasDerivAt (normalizedSquare p (N+1)) _ x at hd
  have hz := hx.deriv_eq_zero
  rw [hd.deriv] at hz
  have hz' := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 (pow_ne_zero _ hb))
  have hf : (2 * (x ^ 2 + 1) ^ N) * (p * criticalPoly p (N + 1)).eval x = 0 := by
    simp only [criticalPoly, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_C]
    simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, Nat.reduceSub, pow_one, mul_one] at hz'
    rw [pow_succ (x ^ 2 + 1) N] at hz'
    convert hz' using 1
    ring
  exact (mul_eq_zero.mp hf).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero N hb))

/-- Roots of this polynomial sample every sign region of a finite nonzero family. -/
noncomputable def samplePoly (p : ℝ[X]) (N : ℕ) : ℝ[X] :=
  p * criticalPoly p (N + 1)

theorem samplePoly_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {N : ℕ}
    (hN : p.natDegree ≤ N) : samplePoly p N ≠ 0 :=
  mul_ne_zero hp (criticalPoly_ne_zero hp (by omega))

theorem exists_root_same_sign {ι : Type*} [Fintype ι] (p : ι → ℝ[X])
    (hp : ∀ i, p i ≠ 0) (N : ℕ) (hN : (∏ i, p i).natDegree ≤ N) (x : ℝ) :
    ∃ y ∈ (samplePoly (∏ i, p i) N).roots.toFinset,
      ∀ i, SignType.sign ((p i).eval y) = SignType.sign ((p i).eval x) := by
  classical
  let P := ∏ i, p i
  change P.natDegree ≤ N at hN
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  have hsample : samplePoly P N ≠ 0 := samplePoly_ne_zero hP hN
  have hzero : ∀ y, (∃ i, (p i).eval y = 0) → normalizedSquare P (N + 1) y = 0 := by
    rintro y ⟨i, hi⟩
    have hy : P.eval y = 0 := by
      simp only [P, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [normalizedSquare, hy]
  by_cases hx : ∃ i, (p i).eval x = 0
  · obtain ⟨i, hi⟩ := hx
    refine ⟨x, ?_, fun _ => rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hsample]
    rw [IsRoot, samplePoly, eval_mul]
    apply mul_eq_zero.mpr ∘ Or.inl
    simp only [P, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  · have hx' : ∀ i, (p i).eval x ≠ 0 := by simpa using hx
    have hPx : P.eval x ≠ 0 := by
      simp only [P, eval_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hx' i)
    obtain ⟨y, hy, hmax⟩ := exists_same_sign_isLocalMax (fun i => (p i).eval)
      (fun i => (p i).differentiable.continuous) (normalizedSquare P (N + 1))
      (continuous_normalizedSquare P (N + 1))
      (tendsto_normalizedSquare hP (by omega)) hzero x hx' (normalizedSquare_pos hPx)
    refine ⟨y, ?_, hy⟩
    rw [Multiset.mem_toFinset, mem_roots hsample]
    exact eval_mul_criticalPoly_eq_zero hmax

end Submission.Helpers
