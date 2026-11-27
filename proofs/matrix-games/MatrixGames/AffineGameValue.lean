import MatrixGames.FiniteGameEndpointMoments

/-! Recentring, rescaling and perturbing the original finite game. -/
namespace GameUniqueness
open scoped BigOperators

variable {R C : Type*} [Fintype R] [Fintype C]

omit [Fintype R] in
private theorem rowPay_affine (A : R → C → ℝ) (a m : ℝ) {q : C → ℝ}
    (hq : IsStrategy q) (i : R) :
    rowPay (fun i j => a*A i j+m) q i = a*rowPay A q i+m := by
  simp only [rowPay,add_mul,Finset.sum_add_distrib, mul_assoc,← Finset.mul_sum,hq.2,mul_one]

omit [Fintype C] in
private theorem colPay_affine (A : R → C → ℝ) (a m : ℝ) {p : R → ℝ}
    (hp : IsStrategy p) (j : C) :
    colPay (fun i j => a*A i j+m) p j = a*colPay A p j+m := by
  simp only [colPay,mul_add,Finset.sum_add_distrib, mul_left_comm (p _) a,
    ← Finset.mul_sum, ← Finset.sum_mul,hp.2,one_mul]

/-- A positive affine transformation preserves both optimal faces. -/
theorem optimal_affine (A : R → C → ℝ) (a m : ℝ) (ha : 0 < a) (v : ℝ)
    (p : R → ℝ) (q : C → ℝ) :
    (RowOptimalAt (fun i j => a*A i j+m) (a*v+m) p ↔ RowOptimalAt A v p) ∧
    (ColOptimalAt (fun i j => a*A i j+m) (a*v+m) q ↔ ColOptimalAt A v q) := by
  constructor
  · constructor <;> rintro ⟨h,H⟩ <;> refine ⟨h,fun j => ?_⟩
    · simpa [colPay_affine A a m h,ha] using H j
    · rw [colPay_affine A a m h]; exact add_le_add_right (mul_le_mul_of_nonneg_left (H j) ha.le) _
  · constructor <;> rintro ⟨h,H⟩ <;> refine ⟨h,fun i => ?_⟩
    · simpa [rowPay_affine A a m h,ha] using H i
    · rw [rowPay_affine A a m h]; exact add_le_add_right (mul_le_mul_of_nonneg_left (H i) ha.le) _

theorem boardValue_affine {n : ℕ} (hn : 0 < n) (b : Fin n → Fin n → ℝ)
    (a m : ℝ) (ha : 0 ≤ a) :
    boardValue hn (fun j i => a*b j i+m) = a*boardValue hn b+m := by
  obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn b
  obtain ⟨p',q',hp',hq'⟩ := boardValue_spec hn (fun j i => a*b j i+m)
  apply saddle_value_unique hp' hq' (p' := p) (q' := q)
  · refine ⟨hp.1,fun j => ?_⟩
    rw [colPay_affine _ _ _ hp.1]; exact add_le_add_right (mul_le_mul_of_nonneg_left (hp.2 j) ha) _
  · refine ⟨hq.1,fun i => ?_⟩
    rw [rowPay_affine _ _ _ hq.1]; exact add_le_add_right (mul_le_mul_of_nonneg_left (hq.2 i) ha) _

theorem boardValue_mono {n : ℕ} (hn : 0 < n) {b d : Fin n → Fin n → ℝ}
    (h : ∀ j i, b j i ≤ d j i) : boardValue hn b ≤ boardValue hn d := by
  obtain ⟨p,q,hp,_⟩ := boardValue_spec hn b
  obtain ⟨_,q',_,hq'⟩ := boardValue_spec hn d
  apply weak_duality (p := p) (q := q') _ hq'
  exact ⟨hp.1, fun j => (hp.2 j).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h j i) (hp.1.1 i))⟩

/-- A bounded entrywise perturbation changes the value by at most its radius. -/
theorem boardValue_perturb {n : ℕ} (hn : 0 < n) {b d : Fin n → Fin n → ℝ}
    (ε : ℝ) (h : ∀ j i, |b j i-d j i| ≤ ε) :
    |boardValue hn b-boardValue hn d| ≤ ε := by
  have H {u w : Fin n → Fin n → ℝ} (hh : ∀ j i, u j i ≤ w j i+ε) :
      boardValue hn u ≤ boardValue hn w+ε := by
    have ht := boardValue_affine hn w 1 ε zero_le_one
    simp only [one_mul] at ht
    exact (boardValue_mono hn hh).trans_eq ht
  have hl := H (u := d) (w := b) (fun j i => by linarith [(abs_le.mp (h j i)).1])
  have hr := H (u := b) (w := d) (fun j i => by linarith [(abs_le.mp (h j i)).2])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end GameUniqueness
