import MatrixGames.EquilibriumCertificates.FiniteOracleSandwich
import MatrixGames.EquilibriumCertificates.CompetitiveMinimaxComparison
import MatrixGames.EquilibriumCertificates.PairedActionCoverage

/-! # Finite local competitive optimizations with a free reference center

Every center has its own table. Its risk constraint ranges over all real
boards, and its charge is compared with a common denominator on the
center's box. Taking the worst local value keeps centers as free variables.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
open MeasureTheory Set Behavioral FiniteChannel BlockContrast OracleBudget
open scoped NNReal ENNReal
noncomputable section
variable {n m H N : ℕ} {η ξ : ℚ}
abbrev Matrix (n m : ℕ) := Fin n→Fin m→ℝ
def near (o : Cell n m→ℝ) (v : ℝ) (A : Matrix n m) := ∀ i,|A i.1 i.2-o i|≤v

def price {W : Finset ℤ} (T : Public (Cell n m) W n m N H) (o : Cell n m→ℝ)
    (v h r : ℝ) (rp : 0<r) (yp : 0<η) (xp : 0<ξ) (ε : ℝ) (U : ℕ) (d : Matrix n m→ℝ≥0∞) :=
  ⨆ B : {B : Matrix n m // near o v B}, physicalPrice T (gridEncoder W o h r rp) yp xp B.1 ε U/d B.1

def localValue (W : Finset ℤ) (o : Cell n m→ℝ) (v h r : ℝ) (rp : 0<r)
    (yp : 0<η) (xp : 0<ξ) (ε α : ℝ) (U H N : ℕ) (d : Matrix n m→ℝ≥0∞) :=
  ⨅ T : {T : Public (Cell n m) W n m N H // physicalGood T (gridEncoder W o h r rp) yp xp ε α},
    price T.1 o v h r rp yp xp ε U d

def value (W : Finset ℤ) (v h r : ℝ) (rp : 0<r) (yp : 0<η) (xp : 0<ξ)
    (ε α : ℝ) (U H N : ℕ) (d : Matrix n m→ℝ≥0∞) :=
  ⨆ o : Cell n m→ℝ, localValue W o v h r rp yp xp ε α U H N d

def floorBound (n m : ℕ) (δ : ℚ) : ℚ := (1-δ)*max (n/2:ℕ) (m/2:ℕ)

theorem floor_pointwise [Nontrivial (Fin n)] [Nontrivial (Fin m)] (A : Matrix n m) (c : ℝ≥0)
    (ε : ℝ) {δ : ℚ} (lo : 0≤δ) (hi : δ≤1) :
    ENNReal.ofReal (floorBound n m δ:ℝ) ≤ pointwise A c ε (δ:ℝ) := by
  have p := pointwise_ge_paired_action_coverage A c ε (δ:ℝ)
  have low : (0:ℝ)≤δ := by exact_mod_cast lo
  have high : (δ:ℝ)≤1 := by exact_mod_cast hi
  have eq : (floorBound n m δ:ℝ)=(1-(δ:ℝ))*(max (n/2) (m/2):ℕ) := by simp [floorBound]
  rw [eq,ENNReal.ofReal_mul (sub_nonneg.mpr high),ENNReal.ofReal_natCast,ENNReal.ofReal_sub _ low]
  rw [ENNReal.ofReal_one]
  change (1-ENNReal.ofReal (δ:ℝ))*((max (n/2) (m/2):ℕ):ℝ≥0∞)≤_
  rcases le_total (n/2) (m/2) with h|h
  · rw [max_eq_right h]; simpa only [max_eq_right (Nat.cast_le.mpr h : ((n/2:ℕ):ℝ≥0∞)≤(m/2:ℕ)),mul_comm] using p
  · rw [max_eq_left h]; simpa only [max_eq_left (Nat.cast_le.mpr h : ((m/2:ℕ):ℝ≥0∞)≤(n/2:ℕ)),mul_comm] using p

theorem floor_positive (n m : ℕ) [Nontrivial (Fin n)] {δ : ℚ} (dp : δ<1) : 0<floorBound n m δ := by
  have two : 1<n := by simpa using Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial (Fin n))
  have pos : 0<max (n/2) (m/2) := (show 0<n/2 by omega).trans_le (le_max_left ..)
  exact mul_pos (sub_pos.mpr dp) (by exact_mod_cast pos)

theorem ratio_of_rule {c : ℝ≥0} {ε δ : ℝ} (P : Rule n m) (A : Matrix n m)
    (pos : 0<pointwise A c ε δ) (fin : pointwise A c ε δ≠⊤) (E : CellLaws A c) :
    expected P E ≤ruleRatio P c ε δ*pointwise A c ε δ :=
  (le_iSup (fun F : CellLaws A c => expected P F) E).trans ((ENNReal.div_le_iff pos.ne' fin).mp (named_ratio_le P A c ε δ))

theorem ratio_of_local {W : Finset ℤ} (T : Public (Cell n m) W n m N H) (o : Cell n m→ℝ)
    (v h r : ℝ) (rp : 0<r) (yp : 0<η) (xp : 0<ξ) (ε : ℝ) (U : ℕ) (d : Matrix n m→ℝ≥0∞)
    {A : Matrix n m} (inside : near o v A) (pos : 0<d A) (fin : d A≠⊤) :
    physicalPrice T (gridEncoder W o h r rp) yp xp A ε U ≤ price T o v h r rp yp xp ε U d*d A :=
  (ENNReal.div_le_iff pos.ne' fin).mp (le_iSup
    (fun B : {B : Matrix n m // near o v B} => physicalPrice T (gridEncoder W o h r rp) yp xp B.1 ε U/d B.1) ⟨A,inside⟩)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
