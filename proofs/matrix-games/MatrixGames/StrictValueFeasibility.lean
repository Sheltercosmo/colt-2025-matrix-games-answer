import MatrixGames.FiniteMatrixMinimax
import MatrixGames.CentralHyperplaneArrangements

open scoped BigOperators
namespace GameUniqueness
variable {R C : Type*} [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]

/-- Strict negativity of the game value is an open cone feasibility question,
even for matrices with exact ties. -/
theorem negative_iff_strict_vector {A : R → C → ℝ} {v : ℝ}
    {p : R → ℝ} {q : C → ℝ} (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q) :
    v < 0 ↔ ∃ x : C → ℝ, (∀ j, 0 < x j) ∧ ∀ i, rowPay A x i < 0 := by
  classical
  constructor
  · intro hv
    let b := 1 + ∑ i : R, |∑ j : C, A i j|
    have hb : 0 < b := by dsimp [b]; positivity
    let ε := -v / (2*b)
    have he : 0 < ε := div_pos (neg_pos.mpr hv) (by positivity)
    refine ⟨fun j => q j + ε, fun j => add_pos_of_nonneg_of_pos (hq.1.1 j) he, ?_⟩
    intro i
    have hsum : (∑ j, A i j) ≤ b := calc
      _ ≤ |∑ j, A i j| := le_abs_self _
      _ ≤ ∑ r : R, |∑ j : C, A r j| :=
        Finset.single_le_sum (f := fun r : R => |∑ j : C, A r j|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ b := by dsimp [b]; linarith
    have hid : ε * b = -v / 2 := by
      dsimp [ε]
      field_simp [hb.ne']
      ring
    have hpay : rowPay A (fun j => q j + ε) i = rowPay A q i + (∑ j, A i j) * ε := by
      simp [rowPay,mul_add,Finset.sum_add_distrib,Finset.sum_mul]
    rw [hpay]
    have hbnd := mul_le_mul_of_nonneg_right hsum he.le
    rw [mul_comm b ε,hid] at hbnd
    linarith only [hq.2 i, hbnd, hv]
  · rintro ⟨x,hpos,hneg⟩
    let s := ∑ j, x j
    have hs : 0 < s := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
    let z := fun j => x j / s
    have hz : IsStrategy z := ⟨fun j => div_nonneg (hpos j).le hs.le, by
      dsimp [z]; rw [← Finset.sum_div]; exact div_self hs.ne'⟩
    have hzr (i : R) : rowPay A z i < 0 := by
      simpa [rowPay,z,mul_div_assoc,Finset.sum_div] using div_neg_of_neg_of_pos (hneg i) hs
    let ranges := Finset.univ.image (rowPay A z)
    have hn : ranges.Nonempty := Finset.univ_nonempty.image _
    let u := ranges.max' hn
    have hu : u < 0 := by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (ranges.max'_mem hn)
      change ranges.max' hn < 0
      rw [← hi]
      exact hzr i
    exact (weak_duality hp (show ColOptimalAt A u z from
      ⟨hz,fun i => Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩)).trans_lt hu

def signScalar (b : Bool) : ℝ := if b then 1 else -1
def flipped (A : R → C → ℝ) (r : R → Bool) (c : C → Bool) (i : R) (j : C) :=
  signScalar (r i) * A i j * signScalar (c j)

omit [Fintype R] [Nonempty R] [Nonempty C] in
private theorem rowPay_flip (A : R → C → ℝ) (r : R → Bool) (c : C → Bool)
    (x : C → ℝ) (i : R) :
    rowPay (flipped A r c) x i = signScalar (r i) * rowPay A (fun j => signScalar (c j) * x j) i := by
  unfold rowPay flipped
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem flipped_negative_iff (A : R → C → ℝ) (r : R → Bool) (c : C → Bool)
    {p : R → ℝ} {q : C → ℝ} {v : ℝ}
    (hp : RowOptimalAt (flipped A r c) v p) (hq : ColOptimalAt (flipped A r c) v q) :
    v < 0 ↔ ∃ x : C → ℝ, (∀ j, 0 < signScalar (c j) * x j) ∧
      ∀ i, signScalar (r i) * rowPay A x i < 0 := by
  rw [negative_iff_strict_vector hp hq]
  have cancel (b : Bool) (z : ℝ) : signScalar b * (signScalar b * z) = z := by
    cases b <;> simp [signScalar]
  constructor
  · rintro ⟨x,hx,hy⟩
    refine ⟨fun j => signScalar (c j) * x j,fun j => (cancel _ _).symm ▸ hx j,?_⟩
    intro i
    rw [← rowPay_flip]
    exact hy i
  · rintro ⟨x,hx,hy⟩
    refine ⟨fun j => signScalar (c j) * x j,hx,?_⟩
    intro i
    simpa only [rowPay_flip, cancel] using hy i

end GameUniqueness
