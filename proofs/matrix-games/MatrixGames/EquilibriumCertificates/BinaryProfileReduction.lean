import MatrixGames.EquilibriumCertificates.BinaryQuarticProfile

/-! # Four constraints for the binary small-success radius

The two coordinate widths yield a product of two maxima, each with three
terms. Four comparisons suffice, including when either boundary distance
vanishes. The existing square-root threshold takes care of the capped widths.
-/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame

open Finset Real Set

private theorem four_products_iff {ε P Q Z B : ℝ} (he : 0 ≤ ε) (hz : 0 ≤ Z)
    (baseline : ε * ε ≤ B) :
    (∀ i j : Fin 3, ![ε, P, Z] i * ![ε, Q, Z] j ≤ B) ↔
      ε * max P Q ≤ B ∧ P * Q ≤ B ∧ max P Q * Z ≤ B ∧ Z * Z ≤ B := by
  constructor
  · intro h
    have eP : ε * P ≤ B := by simpa [mul_comm] using h 1 0
    have eQ : ε * Q ≤ B := by simpa using h 0 1
    have PZ : P * Z ≤ B := by simpa using h 1 2
    have QZ : Q * Z ≤ B := by simpa [mul_comm] using h 2 1
    exact ⟨by rw [mul_max_of_nonneg _ _ he]; exact max_le eP eQ,
      by simpa using h 1 1,
      by rw [max_mul_of_nonneg _ _ hz]; exact max_le PZ QZ,
      by simpa using h 2 2⟩
  · rintro ⟨edge, interior, cubic, quartic⟩
    have eP := (mul_le_mul_of_nonneg_left (le_max_left P Q) he).trans edge
    have eQ := (mul_le_mul_of_nonneg_left (le_max_right P Q) he).trans edge
    have PZ := (mul_le_mul_of_nonneg_right (le_max_left P Q) hz).trans cubic
    have QZ := (mul_le_mul_of_nonneg_right (le_max_right P Q) hz).trans cubic
    have eZ : ε * Z ≤ B := by
      rcases le_total ε Z with h|h
      · exact (mul_le_mul_of_nonneg_right h hz).trans quartic
      · exact (mul_le_mul_of_nonneg_left h he).trans baseline
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | assumption | simpa [mul_comm] using eP |
        simpa [mul_comm] using QZ | simpa [mul_comm] using eZ

private theorem root_comparison {H p q ε α r : ℝ} (ha : 0 < α) (hr : 0 < r)
    (i j : Fin 3) (mem : (i,j) ∈ active H p q ε) :
    r ≤ termRoot H p q ε α (i,j) ↔
      (coeff H p ε i * coeff H q ε j) * r ^ (i.val+j.val) ≤ ε^2/α := by
  obtain ⟨degree, positive⟩ := (mem_filter.mp mem).2
  unfold termRoot
  rw [Real.le_rpow_inv_iff_of_pos hr.le (div_nonneg (div_nonneg (sq_nonneg _) ha.le)
    positive.le) (Nat.cast_pos.mpr degree), Real.rpow_natCast, le_div_iff₀ positive,
    mul_comm (coeff H p ε i * coeff H q ε j)]

/-- Above the common square-root allowance, the binary profile is controlled by
one linear, one quadratic, one cubic, and one quartic comparison. The scaled
form never divides by a boundary distance and therefore includes pure anchors. -/
theorem profile_superlevel_four {H p q ε α r : ℝ} (hH : 0 < H) (hp : p ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (he : 0 < ε) (ha : 0 < α) (hl : α < 1) (hr : 0 < r) :
    α ≤ profile H p q ε r ↔ r ≤ ε / sqrt α ∨
      (ε * max p q) * r ≤ ε^2/α ∧
      (p*q) * r^2 ≤ ε^2/α ∧
      (max p q/H) * r^3 ≤ ε^2/α ∧
      (1/H^2) * r^4 ≤ ε^2/α := by
  have nonempty : (active H p q ε).Nonempty := by
    refine ⟨(2,2), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp [coeff, hH.ne']
  have baseline : ε*ε ≤ ε^2/α := by
    apply (le_div_iff₀ ha).2
    nlinarith only [mul_le_mul_of_nonneg_left hl.le (sq_nonneg ε)]
  rw [profile_superlevel hH.le hp hq he ha hl hr, quarticRoot,
    dif_pos ⟨nonempty,hH.ne'⟩, le_max_iff]
  apply or_congr_right
  have expand : (r ≤ (active H p q ε).inf' nonempty (termRoot H p q ε α)) ↔
      ∀ i j : Fin 3, (coeff H p ε i * coeff H q ε j) * r^(i.val+j.val) ≤ ε^2/α := by
    constructor
    · intro bound i j
      by_cases mem : (i,j) ∈ active H p q ε
      · exact (root_comparison ha hr i j mem).mp (bound.trans (Finset.inf'_le _ mem))
      · have absent : ¬(0 < i.val+j.val ∧ 0 < coeff H p ε i*coeff H q ε j) :=
          fun h => mem (mem_filter.mpr ⟨mem_univ _,h⟩)
        rw [not_and_or,not_lt,not_lt] at absent
        rcases absent with degree|coefficient
        · have i0 : i=0 := Fin.ext (by dsimp at degree ⊢; omega)
          have j0 : j=0 := Fin.ext (by dsimp at degree ⊢; omega)
          subst i; subst j; simpa [coeff] using baseline
        · exact (mul_nonpos_of_nonpos_of_nonneg coefficient (pow_nonneg hr.le _)).trans
            (div_nonneg (sq_nonneg ε) ha.le)
    · intro h
      apply Finset.le_inf'
      rintro ⟨i,j⟩ mem
      exact (root_comparison ha hr i j mem).mpr (h i j)
  have factor (a : ℝ) (i : Fin 3) :
      coeff H a ε i * r^i.val = ![ε,a*r,r^2/H] i := by
    fin_cases i <;> simp [coeff]
    ring
  have products (i j : Fin 3) :
      (coeff H p ε i * coeff H q ε j) * r^(i.val+j.val) =
        ![ε,p*r,r^2/H] i * ![ε,q*r,r^2/H] j := by
    rw [←factor, ←factor, pow_add]; ring
  rw [expand]
  simp_rw [products]
  rw [four_products_iff he.le (div_nonneg (sq_nonneg _) hH.le) baseline,
    ←max_mul_of_nonneg _ _ hr.le]
  ring_nf

/-- When the interaction is zero the square-root allowance is exact. -/
theorem profile_superlevel_zero_interaction {p q ε α r : ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (he : 0 < ε) (ha : 0 < α) (hl : α < 1) (hr : 0 < r) :
    α ≤ profile 0 p q ε r ↔ r ≤ ε / sqrt α := by
  simpa [quarticRoot] using (profile_superlevel (H:=0) le_rfl hp hq he ha hl hr)

private theorem positive_monomial_root {c r b : ℝ} {k : ℕ}
    (hc : 0 ≤ c) (hr : 0 < r) (hb : 0 ≤ b) (hk : 0 < k) :
    c * r^k ≤ b ↔ (0 < c → r ≤ (b/c)^((k : ℝ)⁻¹)) := by
  by_cases pos : 0 < c
  · simp only [pos, forall_const]
    rw [Real.le_rpow_inv_iff_of_pos hr.le (div_nonneg hb pos.le) (Nat.cast_pos.mpr hk),
      Real.rpow_natCast, le_div_iff₀ pos, mul_comm c]
  · have zero : c = 0 := le_antisymm (le_of_not_gt pos) hc
    simp [zero, hb]

/-- The four individual radical cutoffs. Conditional inequalities omit a
vanishing coefficient. The quartic coefficient is always positive. -/
theorem profile_superlevel_four_radicals {H p q ε α r : ℝ}
    (hH : 0 < H) (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (he : 0 < ε) (ha : 0 < α) (hl : α < 1) (hr : 0 < r) :
    α ≤ profile H p q ε r ↔ r ≤ ε / sqrt α ∨
      (0 < max p q → r ≤ ε/(α*max p q)) ∧
      (0 < p*q → r ≤ sqrt (ε^2/(α*(p*q)))) ∧
      (0 < max p q → r ≤ (ε^2*H/(α*max p q))^((3:ℝ)⁻¹)) ∧
      r ≤ (ε^2*H^2/α)^((4:ℝ)⁻¹) := by
  have v := hp.1.trans (le_max_left p q)
  have budget := div_nonneg (sq_nonneg ε) ha.le
  rw [profile_superlevel_four hH hp hq he ha hl hr]
  apply or_congr_right
  have linear : (ε * max p q) * r ≤ ε^2/α ↔
      (0 < max p q → r ≤ ε/(α*max p q)) := by
    by_cases positive : 0 < max p q
    · simp only [positive, forall_const]
      rw [le_div_iff₀ ha, le_div_iff₀ (mul_pos ha positive)]
      calc
        ε * max p q * r * α ≤ ε^2 ↔ ε * (r * (α * max p q)) ≤ ε * ε := by ring_nf
        _ ↔ r * (α * max p q) ≤ ε := mul_le_mul_left he
    · have zero := le_antisymm (le_of_not_gt positive) v
      simp [zero, budget]
  rw [linear, positive_monomial_root (mul_nonneg hp.1 hq.1) hr budget (by decide : 0 < 2),
    positive_monomial_root (div_nonneg v hH.le) hr budget (by decide : 0 < 3),
    positive_monomial_root (by positivity : 0 ≤ 1/H^2) hr budget (by decide : 0 < 4)]
  norm_num only [Nat.cast_ofNat, Real.sqrt_eq_rpow, one_div]
  have cubic_pos : 0 < max p q / H ↔ 0 < max p q := div_pos_iff_of_pos_right hH
  have quartic_pos : 0 < (H^2)⁻¹ := by positivity
  simp only [cubic_pos, quartic_pos, forall_const]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]


end GameUniqueness.EquilibriumCertificates.BinaryGame
