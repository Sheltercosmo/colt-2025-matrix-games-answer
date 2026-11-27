import MatrixGames.EquilibriumCertificates.OrderedRingCircuits

/-! # Closed rational-margin subsets of a semialgebraic feasibility set

A strict polynomial inequality acquires a closed positive margin. At every
feasible point all finitely many active strict inequalities admit one common
margin. This also handles Boolean combinations and lower-dimensional sets.
-/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Set
variable {V : Type*}

def closedCore (r : ℚ) : Formula V → Bool → Formula V
  | .verum,true => .verum
  | .verum,false => .neg .verum
  | .le f g,true => .le f g
  | .le f g,false => .le (.add g (.rational r)) f
  | .conj f g,true => .conj (closedCore r f true) (closedCore r g true)
  | .conj f g,false => .disj (closedCore r f false) (closedCore r g false)
  | .disj f g,true => .disj (closedCore r f true) (closedCore r g true)
  | .disj f g,false => .conj (closedCore r f false) (closedCore r g false)
  | .neg f,b => closedCore r f (!b)

theorem continuous_term (f : Term V) : Continuous (fun x : V→ℝ => f.eval x) := by
  induction f with
  | rational _ => exact continuous_const
  | var v => exact continuous_apply v
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | neg _ hf => exact hf.neg

theorem closed_core (r : ℚ) (φ : Formula V) (b : Bool) :
    IsClosed {x : V→ℝ | (closedCore r φ b).holds x} := by
  induction φ generalizing b with
  | verum => cases b <;> simp [closedCore,Formula.holds]
  | le f g => cases b <;> exact isClosed_le (continuous_term _) (continuous_term _)
  | conj f g hf hg =>
    cases b
    · exact (hf false).union (hg false)
    · exact (hf true).inter (hg true)
  | disj f g hf hg =>
    cases b
    · exact (hf false).inter (hg false)
    · exact (hf true).union (hg true)
  | neg f hf => exact hf (!b)

theorem closed_core_sound (r : ℚ) (rp : 0<r) (φ : Formula V) (x : V→ℝ) :
    ((closedCore r φ true).holds x → φ.holds x) ∧ ((closedCore r φ false).holds x → ¬φ.holds x) := by
  have h : 0<(r:ℝ) := Rat.cast_pos.mpr rp
  induction φ with
  | verum => simp [closedCore,Formula.holds]
  | le f g => simp only [closedCore,Formula.holds,Term.eval]; constructor <;> intro w <;> linarith
  | conj f g hf hg => simp only [closedCore,Formula.holds]; tauto
  | disj f g hf hg => simp only [closedCore,Formula.holds]; tauto
  | neg f hf => simp only [closedCore,Formula.holds,Bool.not_true,Bool.not_false]; tauto

theorem closed_core_complete (φ : Formula V) (x : V→ℝ) : ∃ t : ℝ,0<t ∧ ∀ r : ℚ,0<r→(r:ℝ)≤t →
    ((closedCore r φ true).holds x ↔ φ.holds x) ∧ ((closedCore r φ false).holds x ↔ ¬φ.holds x) := by
  classical
  induction φ with
  | verum => exact ⟨1,one_pos,fun _ _ _ => by simp [closedCore,Formula.holds]⟩
  | le f g =>
    by_cases p : f.eval x≤g.eval x
    · refine ⟨1,one_pos,fun r rp _ => ?_⟩
      have : 0<(r:ℝ) := Rat.cast_pos.mpr rp
      simp only [closedCore,Formula.holds,Term.eval,iff_self,true_and]
      constructor <;> intro z <;> linarith
    · refine ⟨f.eval x-g.eval x,by linarith,fun r _ h => ?_⟩
      simp only [closedCore,Formula.holds,Term.eval,iff_self,true_and]
      constructor <;> intro z <;> linarith
  | conj f g hf hg =>
    obtain ⟨t,p,ft⟩ := hf; obtain ⟨u,q,gt⟩ := hg
    refine ⟨min t u,lt_min p q,fun r rp h => ?_⟩
    have a := ft r rp (h.trans (min_le_left ..)); have b := gt r rp (h.trans (min_le_right ..))
    simp only [closedCore,Formula.holds]; tauto
  | disj f g hf hg =>
    obtain ⟨t,p,ft⟩ := hf; obtain ⟨u,q,gt⟩ := hg
    refine ⟨min t u,lt_min p q,fun r rp h => ?_⟩
    have a := ft r rp (h.trans (min_le_left ..)); have b := gt r rp (h.trans (min_le_right ..))
    simp only [closedCore,Formula.holds]; tauto
  | neg f hf =>
    obtain ⟨t,p,ft⟩ := hf; refine ⟨t,p,fun r rp h => ?_⟩
    have a := ft r rp h
    simp only [closedCore,Formula.holds,Bool.not_true,Bool.not_false]; tauto

end GameUniqueness.EquilibriumCertificates.OrderedRing

