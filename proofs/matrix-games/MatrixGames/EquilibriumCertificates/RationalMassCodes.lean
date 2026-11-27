import MatrixGames.EquilibriumCertificates.RationalWeightTransport

/-! # Common-denominator codes for rounded masses

Both the retained masses and the barycentric remainder have an integer
numerator between zero and the prescribed denominator.
-/

namespace GameUniqueness.EquilibriumCertificates.RationalWeights
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def numerator (J : ℕ) (p : I→ℝ) (i : I) : ℕ := ⌊(J:ℝ)*p i⌋₊

theorem numerator_sum {J : ℕ} {p : I→ℝ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1) :
    ∑ i,numerator J p i≤J := by
  have a : (∑ i,((numerator J p i:ℕ):ℝ)) ≤ ∑ i,(J:ℝ)*p i :=
    sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg J) (nn i))
  rw [←mul_sum,full,mul_one] at a
  exact_mod_cast a

def counts {J : ℕ} {p : I→ℝ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1) : Option I→Fin (J+1)
  | none => ⟨J-∑ i,numerator J p i,by omega⟩
  | some i => ⟨numerator J p i,Nat.lt_succ_of_le ((single_le_sum (f:=numerator J p) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (numerator_sum nn full))⟩

theorem counts_mass {J : ℕ} (jp : 0<J) {p : I→ℝ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1)
    (j : Option I) : ((counts (J:=J) nn full j:ℕ):ℚ)/J=column J p j := by
  cases j with
  | some i => rfl
  | none =>
    change ((J-∑ i,numerator J p i:ℕ):ℚ)/J=1-∑ i,((numerator J p i:ℕ):ℚ)/J
    rw [Nat.cast_sub (numerator_sum nn full),Nat.cast_sum,sub_div,div_self (by exact_mod_cast jp.ne'),sum_div]

theorem sites_bounded {J : ℕ} (jp : 0<J) {p : I→ℝ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1)
    {x : I→ℝ} {B : ℝ} (bp : 0≤B) (bd : ∀ i,|x i|≤B) (j : Option I) : |site J p x j|≤B := by
  cases j with
  | some i => exact bd i
  | none =>
    change |barycenter J p x|≤B
    rcases (spare_bounds jp nn full).1.eq_or_lt with z|pos
    · simp [barycenter,←z,bp]
    rw [barycenter,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i,lost J p i*B := sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (kept_bounds jp nn i).2.1]
        exact mul_le_mul_of_nonneg_left (bd i) (kept_bounds jp nn i).2.1
      _ = _ := by rw [←sum_mul,lost_total J full,mul_comm]

end
end GameUniqueness.EquilibriumCertificates.RationalWeights
