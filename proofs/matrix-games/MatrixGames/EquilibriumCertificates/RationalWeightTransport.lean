import MatrixGames.EquilibriumCertificates.RationalNoiseWeights
import MatrixGames.EquilibriumCertificates.FiniteConditionalMeans

/-! # A finite transport table for rationalizing the atom weights

Each row keeps its rounded-down mass at its own location. The one spare
column receives all remaining mass, at its barycenter. Every column
therefore has a rational mass with the chosen common denominator.
-/

namespace GameUniqueness.EquilibriumCertificates.RationalWeights
open MeasureTheory Set Finset Real
open scoped BigOperators NNReal ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def column (J : ℕ) (p : I→ℝ) : Option I→ℚ
  | none => spare J p
  | some i => kept J p i

def site (J : ℕ) (p x : I→ℝ) : Option I→ℝ
  | none => barycenter J p x
  | some i => x i

def table (J : ℕ) (p : I→ℝ) (i : I) : Option I→ℝ≥0
  | none => (lost J p i).toNNReal
  | some k => if i=k then (kept J p i:ℝ).toNNReal else 0

variable {p x : I→ℝ} {J : ℕ}

private theorem kept_nn (jp : 0<J) (nn : ∀ i,0≤p i) (i : I) :
    0≤(kept J p i:ℝ) := by exact_mod_cast (kept_bounds jp nn i).1

private theorem table_none (jp : 0<J) (nn : ∀ i,0≤p i) (i : I) :
    (table J p i none:ℝ)=lost J p i := Real.coe_toNNReal _ (kept_bounds jp nn i).2.1

private theorem table_some (jp : 0<J) (nn : ∀ i,0≤p i) (i k : I) :
    (table J p i (some k):ℝ)=if i=k then (kept J p i:ℝ) else 0 := by
  by_cases h : i=k <;> simp [table,h,kept_nn jp nn]

theorem row_total (jp : 0<J) (nn : ∀ i,0≤p i) (i : I) :
    ((∑ j,table J p i j:ℝ≥0):ℝ)=p i := by
  push_cast
  rw [Fintype.sum_option]
  simp only [table_none jp nn,table_some jp nn]
  simp [lost]

theorem column_total (jp : 0<J) (nn : ∀ i,0≤p i) (full : ∑ i,p i=1) (j : Option I) :
    ((∑ i,table J p i j:ℝ≥0):ℝ)=(column J p j:ℝ) := by
  push_cast
  cases j with
  | none => simpa only [table_none jp nn,column] using lost_total J full
  | some k => simp [table_some jp nn,column]

omit [DecidableEq I] in
theorem columns_probability (jp : 0<J) (nn : ∀ i,0≤p i) (full : ∑ i,p i=1) :
    (∀ j,0≤column J p j) ∧ ∑ j,column J p j=1 := by
  constructor
  · intro j
    cases j with
    | none => exact_mod_cast (spare_bounds jp nn full).1
    | some k => exact (kept_bounds jp nn k).1
  · rw [Fintype.sum_option]
    simp [column,spare]

omit [DecidableEq I] in
theorem column_moments (jp : 0<J) (nn : ∀ i,0≤p i) (full : ∑ i,p i=1) (x : I→ℝ) :
    (∑ j,(column J p j:ℝ)*site J p x j)=∑ i,p i*x i ∧
      ∀ t : ℝ,(∑ j,(column J p j:ℝ)*exp (t*site J p x j))≤∑ i,p i*exp (t*x i) := by
  constructor
  · simpa [Fintype.sum_option,column,site,add_comm] using merged_mean jp nn full x
  · intro t
    simpa [Fintype.sum_option,column,site,add_comm] using merged_mgf jp nn full x t

theorem table_displacement (jp : 0<J) (nn : ∀ i,0≤p i) (full : ∑ i,p i=1)
    {B : ℝ} (bp : 0≤B) (bounded : ∀ i,|x i|≤B) :
    ∑ i,∑ j,(table J p i j:ℝ)*|x i-site J p x j|≤2*B*Fintype.card I/J := by
  have eq (i : I) : (∑ j,(table J p i j:ℝ)*|x i-site J p x j|)=lost J p i*|x i-barycenter J p x| := by
    rw [Fintype.sum_option]
    simp only [table_none jp nn,table_some jp nn,site]
    have z (k : I) : (if i=k then (kept J p i:ℝ) else 0)*|x i-x k|=0 := by
      by_cases h : i=k <;> simp [h]
    simp [z]
  simpa only [eq] using merged_transport jp nn full x bp bounded

end
end GameUniqueness.EquilibriumCertificates.RationalWeights
