import MatrixGames.EquilibriumCertificates.BinaryEquilibriumGeometry

/-! # One-sided finite nets of an interval

Clipping the final grid point to the right endpoint allows rounding in
either prescribed direction without enlarging the interval. -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Real Set Finset
noncomputable section

def intervalGrid (l b z : ℝ) : Finset ℝ :=
  (range (⌈(b-l)/z⌉₊+1)).image fun i : ℕ => min b (l+(i:ℝ)*z)

theorem intervalGrid_card {l b z : ℝ} (h : l≤b) (zp : 0<z) :
    ((intervalGrid l b z).card:ℝ) ≤ 2+(b-l)/z := by
  have card : (intervalGrid l b z).card ≤ ⌈(b-l)/z⌉₊+1 := Finset.card_image_le.trans (by simp)
  have ceil := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr h) zp.le)
  exact (Nat.cast_le.mpr card).trans (by push_cast; linarith)

theorem intervalGrid_mem {l b z x : ℝ} (h : l≤b) (zp : 0<z) (hx : x∈intervalGrid l b z) :
    x∈Icc l b := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨le_min h (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) zp.le)),min_le_left _ _⟩

theorem intervalGrid_brackets {l b z x : ℝ} (hx : x∈Icc l b) (zp : 0<z) :
    (∃ t∈intervalGrid l b z, 0≤x-t ∧ x-t≤z) ∧ (∃ t∈intervalGrid l b z, 0≤t-x ∧ t-x≤z) := by
  let u := (x-l)/z
  let w := (b-l)/z
  have up : 0≤u := div_nonneg (sub_nonneg.mpr hx.1) zp.le
  have uw : u≤w := div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) zp.le
  have eq : u*z=x-l := div_mul_cancel₀ _ zp.ne'
  have floorlo := Nat.floor_le up
  have floorhi := Nat.lt_floor_add_one u
  have ceillo := Nat.le_ceil u
  have ceilhi := Nat.ceil_lt_add_one up
  have lo (k : ℕ) (ub : k≤⌈w⌉₊) : min b (l+k*z)∈intervalGrid l b z :=
    mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le ub),rfl⟩
  constructor
  · refine ⟨_,lo ⌊u⌋₊ (Nat.cast_le.mp (floorlo.trans (uw.trans (Nat.le_ceil w)))),?_,?_⟩
    · have := min_le_right b (l+⌊u⌋₊*z)
      linarith only [this,mul_le_mul_of_nonneg_right floorlo zp.le,eq]
    · apply sub_le_iff_le_add.mpr
      rw [←min_add_add_left]
      exact le_min (by linarith [hx.2]) (by nlinarith only [mul_lt_mul_of_pos_right floorhi zp,eq])
  · refine ⟨_,lo ⌈u⌉₊ (Nat.ceil_mono uw),?_,?_⟩
    · apply sub_nonneg.mpr
      exact le_min hx.2 (by linarith only [mul_le_mul_of_nonneg_right ceillo zp.le,eq])
    · nlinarith only [min_le_right b (l+⌈u⌉₊*z),mul_lt_mul_of_pos_right ceilhi zp,eq]

/-- Choose the sign of the residual after multiplication by any signed slope. -/
theorem signed_round {l b z x : ℝ} (hx : x∈Icc l b) (zp : 0<z) (h : ℝ) (down : Prop)
    [Decidable down] : ∃ t∈intervalGrid l b z, |t-x|≤z ∧
      (if down then h*(t-x)≤0 else 0≤h*(t-x)) := by
  obtain ⟨⟨u,hm,uz,ub⟩,⟨v,hn,vz,vb⟩⟩ := intervalGrid_brackets hx zp
  have ua : |u-x|≤z := by rw [abs_of_nonpos (by linarith)]; linarith
  have va : |v-x|≤z := by rw [abs_of_nonneg vz]; exact vb
  rcases le_total 0 h with hp|hnon <;> by_cases choice : down
  · exact ⟨u,hm,ua,by rw [if_pos choice]; exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith)⟩
  · exact ⟨v,hn,va,by rw [if_neg choice]; exact mul_nonneg hp vz⟩
  · exact ⟨v,hn,va,by rw [if_pos choice]; exact mul_nonpos_of_nonpos_of_nonneg hnon vz⟩
  · exact ⟨u,hm,ua,by rw [if_neg choice]; exact mul_nonneg_of_nonpos_of_nonpos hnon (by linarith)⟩

end
end GameUniqueness.EquilibriumCertificates.BinaryGame
