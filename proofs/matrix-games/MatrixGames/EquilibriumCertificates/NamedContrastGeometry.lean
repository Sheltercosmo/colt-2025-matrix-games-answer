import MatrixGames.EquilibriumCertificates.UnilateralDesign
import MatrixGames.EquilibriumCertificates.ScoreTrimming
import MatrixGames.EquilibriumCertificates.CalibratedAssertions

/-! # The contrasts used to certify one named strategy pair -/
namespace GameUniqueness.EquilibriumCertificates
open scoped BigOperators
open BlockContrast
open _root_.EquilibriumCertificates
noncomputable section
variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def rowRead (q : C → ℝ) (i : R) (z : R × C) := if z.1 = i then q z.2 else 0
def colRead (p : R → ℝ) (j : C) (z : R × C) := if z.2 = j then p z.1 else 0
def baseRead (p : R → ℝ) (q : C → ℝ) (z : R × C) := p z.1 * q z.2

def contrastSupport {I : Type*} [Fintype I] (a : I → ℝ) : Finset I :=
  Finset.univ.filter (fun i => a i ≠ 0)

theorem rowRead_gain (B : R → C → ℝ) (q : C → ℝ) (i : R) :
    deviationGain (rowRead q i) (Function.uncurry B) = rowPay B q i := by
  simp [deviationGain,Fintype.sum_prod_type,rowPay,rowRead,ite_mul,mul_comm (q _) _]
theorem colRead_gain (B : R → C → ℝ) (p : R → ℝ) (j : C) :
    deviationGain (colRead p j) (Function.uncurry B) = colPay B p j := by
  simp [deviationGain,Fintype.sum_prod_type_right,colPay,colRead,ite_mul]
theorem baseRead_gain (B : R → C → ℝ) (p : R → ℝ) (q : C → ℝ) :
    deviationGain (baseRead p q) (Function.uncurry B) = baseline B p q := by
  simp [deviationGain,Fintype.sum_prod_type,baseRead,baseline,rowPay,mul_assoc,Finset.mul_sum,
    mul_comm (q _) _]

theorem rowRead_l1 {q : C → ℝ} (hq : IsStrategy q) (i : R) : totalWeight (rowRead q i) = 1 := by
  simp [totalWeight,Fintype.sum_prod_type,rowRead,apply_ite abs,abs_of_nonneg (hq.1 _),hq.2]
theorem colRead_l1 {p : R → ℝ} (hp : IsStrategy p) (j : C) : totalWeight (colRead p j) = 1 := by
  simp [totalWeight,Fintype.sum_prod_type_right,colRead,apply_ite abs,abs_of_nonneg (hp.1 _),hp.2]
theorem baseRead_l1 {p : R → ℝ} {q : C → ℝ} (hp : IsStrategy p) (hq : IsStrategy q) :
    totalWeight (baseRead p q) = 1 := by
  simp [totalWeight,Fintype.sum_prod_type,baseRead,abs_mul,abs_of_nonneg (hp.1 _),
    abs_of_nonneg (hq.1 _),← Finset.mul_sum,hq.2,hp.2]

theorem rowRead_support {q : C → ℝ} (hq : IsStrategy q) (i : R) :
    (contrastSupport (rowRead q i)).card = (support q).card := by
  classical
  have eq : contrastSupport (rowRead q i) = ({i} : Finset R) ×ˢ support q := by
    ext ⟨k,l⟩
    simp only [contrastSupport,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,
      Finset.mem_singleton,support,rowRead]
    by_cases e : k=i
    · simp only [e,if_true,true_and]; exact ⟨fun ne => lt_of_le_of_ne (hq.1 l) ne.symm, fun h => h.ne'⟩
    · simp [e]
  rw [eq,Finset.card_product,Finset.card_singleton,one_mul]
theorem colRead_support {p : R → ℝ} (hp : IsStrategy p) (j : C) :
    (contrastSupport (colRead p j)).card = (support p).card := by
  classical
  have eq : contrastSupport (colRead p j) = support p ×ˢ ({j} : Finset C) := by
    ext ⟨k,l⟩
    simp only [contrastSupport,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,
      Finset.mem_singleton,support,colRead]
    by_cases e : l=j
    · simp only [e,if_true,and_true]; exact ⟨fun ne => lt_of_le_of_ne (hp.1 k) ne.symm, fun h => h.ne'⟩
    · simp [e]
  rw [eq,Finset.card_product,Finset.card_singleton,mul_one]

theorem baseRead_support {p : R → ℝ} {q : C → ℝ} (hp : IsStrategy p) (hq : IsStrategy q) :
    (contrastSupport (baseRead p q)).card = (support p).card * (support q).card := by
  classical
  have eq : contrastSupport (baseRead p q) = support p ×ˢ support q := by
    ext z
    simp only [contrastSupport,baseRead,support,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_product,mul_ne_zero_iff]
    exact ⟨fun h => ⟨lt_of_le_of_ne (hp.1 _) h.1.symm,lt_of_le_of_ne (hq.1 _) h.2.symm⟩,
      fun h => ⟨h.1.ne',h.2.ne'⟩⟩
  rw [eq,Finset.card_product]

theorem heavyRow_support {p : R → ℝ} {q : C → ℝ} (hp : IsStrategy p) (hq : IsStrategy q)
    {i : R} (hi : 0 < p i) :
    (contrastSupport (rowDeviation p q i)).card ≤ (support p).card * (support q).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card
  rintro ⟨k,j⟩ hk
  have h := (Finset.mem_filter.mp hk).2
  change (unitWeight i k - p k)*q j ≠ 0 at h
  have nq := right_ne_zero_of_mul h
  have np : 0 < p k := by
    by_cases eq : k = i
    · simpa [eq] using hi
    · have ne := left_ne_zero_of_mul h
      simp [unitWeight,eq] at ne
      exact lt_of_le_of_ne (hp.1 k) (Ne.symm ne)
  exact Finset.mem_product.mpr ⟨by simpa [support] using np,
    by simpa [support] using lt_of_le_of_ne (hq.1 j) (Ne.symm nq)⟩

theorem heavyCol_support {p : R → ℝ} {q : C → ℝ} (hp : IsStrategy p) (hq : IsStrategy q)
    {j : C} (hj : 0 < q j) :
    (contrastSupport (colDeviation p q j)).card ≤ (support p).card * (support q).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card
  rintro ⟨k,l⟩ hk
  have h := (Finset.mem_filter.mp hk).2
  change p k*(q l - unitWeight j l) ≠ 0 at h
  have np := left_ne_zero_of_mul h
  have nq : 0 < q l := by
    by_cases eq : l = j
    · simpa [eq] using hj
    · have ne := right_ne_zero_of_mul h
      simp [unitWeight,eq] at ne
      exact lt_of_le_of_ne (hq.1 l) (Ne.symm ne)
  exact Finset.mem_product.mpr ⟨by simpa [support] using lt_of_le_of_ne (hp.1 k) (Ne.symm np),
    by simpa [support] using nq⟩

end
end GameUniqueness.EquilibriumCertificates
