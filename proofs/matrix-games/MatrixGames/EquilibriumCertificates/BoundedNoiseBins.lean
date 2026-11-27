import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-! # Finite spatial bins for a bounded real signal

The index set uses rational endpoints. The same integer bounds apply to
every point of every distribution supported in the prescribed interval.
-/
namespace GameUniqueness.EquilibriumCertificates.BoundedNoiseBins
open Set Finset
def indices (B h : ℚ) : Finset ℤ := Finset.Icc ⌊-B/h⌋ ⌊B/h⌋
abbrev Index (B h : ℚ) := ↥(indices B h)

theorem index_mem {B h : ℚ} (hp : 0<h) {x : ℝ} (bd : |x|≤(B:ℝ)) :
    ⌊x/(h:ℝ)⌋∈indices B h := by
  have z : 0<(h:ℝ) := by exact_mod_cast hp
  have e := abs_le.mp bd
  apply Finset.mem_Icc.mpr
  constructor
  · rw [←Rat.floor_cast (α:=ℝ)]
    push_cast
    exact Int.floor_mono ((div_le_div_iff_of_pos_right z).mpr e.1)
  · rw [←Rat.floor_cast (α:=ℝ)]
    push_cast
    exact Int.floor_mono ((div_le_div_iff_of_pos_right z).mpr e.2)

noncomputable def key {Ω : Type*} (X : Ω→ℝ) {B h : ℚ} (hp : 0<h)
    (bd : ∀ w,|X w|≤(B:ℝ)) (w : Ω) : Index B h :=
  ⟨⌊X w/(h:ℝ)⌋,index_mem hp (bd w)⟩

theorem key_measurable {Ω : Type*} [MeasurableSpace Ω] {X : Ω→ℝ} (mx : Measurable X)
    {B h : ℚ} (hp : 0<h) (bd : ∀ w,|X w|≤(B:ℝ)) : Measurable (key X hp bd) :=
  (mx.div_const (h:ℝ)).floor.subtype_mk

theorem edge_error {Ω : Type*} (X : Ω→ℝ) {B h : ℚ} (hp : 0<h)
    (bd : ∀ w,|X w|≤(B:ℝ)) (w : Ω) : |X w-(key X hp bd w:ℤ)*(h:ℝ)|≤(h:ℝ) := by
  have z : 0<(h:ℝ) := by exact_mod_cast hp
  have lo := (le_div_iff₀ z).mp (Int.floor_le (X w/(h:ℝ)))
  have hi := (div_lt_iff₀ z).mp (Int.lt_floor_add_one (X w/(h:ℝ)))
  dsimp [key]
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith

end GameUniqueness.EquilibriumCertificates.BoundedNoiseBins
