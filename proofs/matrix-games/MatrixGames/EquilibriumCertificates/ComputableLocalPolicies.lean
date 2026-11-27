import MatrixGames.EquilibriumCertificates.SemialgebraicPolicyWitness
import MatrixGames.EquilibriumCertificates.RationalCenterPolicySelection
import MatrixGames.EquilibriumCertificates.FreeCenterProfileFormula

/-! # Computable policy tables at rational observation centers -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment PolicyWitness
open scoped ENNReal
variable {n m : ℕ}

/-- Rational approximations to every lottery weight and report coordinate of a
fixed-center table. This definition has no feasibility proof as input. -/
def fixedCenterDigits (g k : GridSpec) (o : Cell n m→ℚ) (price radius s : ℚ) (j : ℕ) : g.Coords n m→ℚ :=
  coordinatesAt _ (fixedCenterPolicy g k o price radius s) j

theorem fixedCenterDigits_correct (g k : GridSpec) (og : g.Valid) (ok : k.Valid) (o : Cell n m→ℚ)
    (price radius s : ℚ) (pp : 0<price) (sn : 0≤s)
    (present : ∃ T : g.Tree n m, fitsCenter g k og ok T (fun i => (o i:ℝ)) price radius s) :
    ∃ T : g.Tree n m, fitsCenter g k og ok T (fun i => (o i:ℝ)) price radius s ∧
      ∀ j i, |(fixedCenterDigits g k o price radius s j i:ℝ)-coordinates T i|≤(2:ℝ)⁻¹^j := by
  obtain ⟨T,fit⟩ := present
  let f := fixedCenterPolicy g k o price radius s
  have yes : f.holds (coordinates T) := (fixedCenterPolicy_iff g k og ok o _ _ _ pp sn _).mpr ⟨T,rfl,fit⟩
  obtain ⟨x,hx,e⟩ := coordinatesAt_correct _ f ⟨_,yes⟩
  obtain ⟨Q,eq,good⟩ := (fixedCenterPolicy_iff g k og ok o _ _ _ pp sn x).mp hx
  exact ⟨Q,good,fun j i => by rw [eq]; exact e j i⟩

/-- Every rational price strictly above a certified upper cut yields a computed
table at each rounded scan center. The same exact table meets the global error
constraint, the local price constraint, and every requested numerical precision. -/
theorem fixedCenterDigits_above_profile (g k : GridSpec) (og : g.Valid) (ok : k.Valid) (radius s f price : ℚ)
    (sp : 0<s) (confidence : 0≤k.confidence) (fn : 0≤f) (over : f<price)
    (cut : profile n m g k og ok radius s≤ENNReal.ofReal (f:ℝ)) :
    ∀ o : Cell n m→ℚ, ∃ T : g.Tree n m, fitsCenter g k og ok T (fun i => (o i:ℝ)) price radius s ∧
      ∀ j i, |(fixedCenterDigits g k o price radius s j i:ℝ)-coordinates T i|≤(2:ℝ)⁻¹^j := by
  have win := (profileCode_cuts g k og ok radius s f sp.le fn).mp ((profileCode_iff g k og ok radius s f sp confidence fn).mpr cut)
  exact fun o => fixedCenterDigits_correct g k og ok o price radius s (fn.trans_lt over) sp.le (win _ _ (Rat.cast_lt.mpr over))

end GameUniqueness.EquilibriumCertificates.OrderedRing

