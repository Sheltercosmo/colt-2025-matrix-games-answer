import MatrixGames.EquilibriumCertificates.SimplexSlices

/-! # Sparse saddles and protected payoff inequalities on a simplex slice -/
namespace GameUniqueness.EquilibriumCertificates.ThinGames
open Set MeasureTheory
open scoped BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

def sliceValue (k : Fin m) (b : Fin m → ℝ) (A : Fin n → Fin m → ℝ) := Selector.v (restrictedBoard k b A)
def sliceRow (k : Fin m) (b : Fin m → ℝ) (A : Fin n → Fin m → ℝ) := Selector.p (restrictedBoard k b A)
def sliceCol (k : Fin m) (b : Fin m → ℝ) (A : Fin n → Fin m → ℝ) :=
  mixture (vertex k b) (Selector.q (restrictedBoard k b A))

omit [NeZero n] [NeZero m] in
theorem row_sparse (k : Fin m) (b : Fin m → ℝ) (A : Fin n → Fin m → ℝ) :
    (support (sliceRow k b A)).card≤m := by simpa using Selector.row_support_le_columns (restrictedBoard k b A)

theorem row_strategy (k : Fin m) (b : Fin m → ℝ) (A : Fin n → Fin m → ℝ) :
    IsStrategy (sliceRow k b A) := (Selector.optimal _).1.1

theorem col_member (k : Fin m) {b : Fin m → ℝ} (hb : IsStrategy b) (A : Fin n → Fin m → ℝ) :
    sliceCol k b A∈slice k b := mix_in_slice _ hb (Selector.optimal _).2.1

theorem col_upper (k : Fin m) (b : Fin m → ℝ) (A : Fin n → Fin m → ℝ) (i : Fin n) :
    rowPay A (sliceCol k b A) i≤sliceValue k b A := by
  rw [sliceCol,rowPay_mixture]; exact (Selector.optimal _).2.2 _

theorem row_lower (k : Fin m) {b q : Fin m → ℝ} (hb : IsStrategy b) (A : Fin n → Fin m → ℝ) (hq : q∈slice k b) :
    sliceValue k b A≤baseline A (sliceRow k b A) q := by
  obtain ⟨w,hw,rfl⟩ := slice_representation k hb hq
  rw [baseline]; simp_rw [rowPay_mixture]; rw [expectedPay_comm]
  calc
    _ = ∑ j,sliceValue k b A*w j := by rw [←Finset.mul_sum,hw.2,mul_one]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ((Selector.optimal _).1.2 j) (hw.1 _)

omit [NeZero n] [NeZero m] in
private theorem upper_mean (A : Fin n → Fin m → ℝ) {p : Fin n → ℝ} (hp : IsStrategy p)
    (q : Fin m → ℝ) {v : ℝ} (up : ∀ i,rowPay A q i≤v) : baseline A p q ≤ v := calc
  _ ≤ ∑ i,p i*v := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (up i) (hp.1 i)
  _ = _ := by rw [←Finset.sum_mul,hp.2,one_mul]

omit [NeZero n] [NeZero m] in
private theorem row_close (A B : Fin n → Fin m → ℝ) (i : Fin n) {q : Fin m → ℝ} (hq : IsStrategy q)
    {a : ℝ} (near : ∀ j,A i j≤B i j+a) : rowPay A q i≤rowPay B q i+a := calc
  _ ≤ ∑ j,(B i j+a)*q j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (near j) (hq.1 j)
  _ = _ := by simp only [add_mul,Finset.sum_add_distrib,←Finset.mul_sum,hq.2,mul_one,rowPay]

omit [NeZero n] [NeZero m] in
private theorem mean_close (A B : Fin n → Fin m → ℝ) {p : Fin n → ℝ} (hp : IsStrategy p)
    {q : Fin m → ℝ} (hq : IsStrategy q) {a : ℝ} (near : ∀ i∈support p,∀ j,A i j≤B i j+a) :
    baseline A p q≤baseline B p q+a := calc
  _ ≤ ∑ i,p i*(rowPay B q i+a) := by
    apply Finset.sum_le_sum; intro i _
    by_cases pos : 0<p i
    · exact mul_le_mul_of_nonneg_left (row_close A B i hq (near i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩))) pos.le
    · simp [le_antisymm (le_of_not_gt pos) (hp.1 i)]
  _ = _ := by simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hp.2,one_mul,baseline]

/-- A given complete coordinate-projection witness can be used alongside
the support of the true maximizing strategy. -/
theorem step_of_witness (k : Fin m) {b : Fin m → ℝ} (hb : IsStrategy b) (A : Fin n → Fin m → ℝ)
    {a : ℝ} (W : Finset (Fin n))
    (wit : ∀ q∈slice k b,(∀ i∈W,rowPay A q i≤sliceValue k b A+2*a) →
      ∃ y∈feasible (slice k b) A (sliceValue k b A+2*a),y k=q k) :
    ∀ B : Fin n → Fin m → ℝ, (∀ i∈W∪support (sliceRow k b A),∀ j,|A i j-B i j|≤a) →
      (∀ i∈support (sliceRow k b B),∀ j,|A i j-B i j|≤a) →
      (∀ q∈slice k b,sliceValue k b A-2*a≤baseline A (sliceRow k b B) q) ∧
      (∃ y∈feasible (slice k b) A (sliceValue k b A+2*a),y k=sliceCol k b B k) := by
  intro B cert active
  have aB : ∀ i∈support (sliceRow k b A),∀ j,A i j≤B i j+a := by
    intro i hi j; linarith [(abs_le.mp (cert i (Finset.mem_union_right _ hi) j)).2]
  have bA : ∀ i∈support (sliceRow k b B),∀ j,B i j≤A i j+a := by
    intro i hi j; linarith [(abs_le.mp (active i hi j)).1]
  have lo : sliceValue k b A≤sliceValue k b B+a :=
    (row_lower k hb A (col_member k hb B)).trans ((mean_close A B (row_strategy k b A) (col_member k hb B).1 aB).trans
      (add_le_add_right (upper_mean B (row_strategy k b A) _ (col_upper k b B)) a))
  have hi : sliceValue k b B≤sliceValue k b A+a :=
    (row_lower k hb B (col_member k hb A)).trans ((mean_close B A (row_strategy k b B) (col_member k hb A).1 bA).trans
      (add_le_add_right (upper_mean A (row_strategy k b B) _ (col_upper k b A)) a))
  constructor
  · intro q hq
    have x := (row_lower k hb B hq).trans (mean_close B A (row_strategy k b B) hq.1 bA)
    linarith
  · apply wit (sliceCol k b B) (col_member k hb B)
    intro i iw
    have x := row_close A B i (col_member k hb B).1 (a:=a) (fun j => by linarith [(abs_le.mp (cert i (Finset.mem_union_left _ iw) j)).2])
    have upper := col_upper k b B i
    linarith

/-- Protected true rows plus the empirical saddle's active rows certify a
new coordinate restriction and a robust maximizing mixture simultaneously. -/
theorem protected_slice_step (k : Fin m) {b : Fin m → ℝ} (hb : IsStrategy b) (A : Fin n → Fin m → ℝ)
    {a : ℝ} (ha : 0≤a) :
    ∃ s : Finset (Fin n),s.card≤3*(m+1) ∧ ∀ B : Fin n → Fin m → ℝ,
      (∀ i∈s,∀ j,|A i j-B i j|≤a) →
      (∀ i∈support (sliceRow k b B),∀ j,|A i j-B i j|≤a) →
      (∀ q∈slice k b,sliceValue k b A-2*a≤baseline A (sliceRow k b B) q) ∧
      (∃ y∈feasible (slice k b) A (sliceValue k b A+2*a),y k=sliceCol k b B k) := by
  classical
  let F := slice k b
  let v := sliceValue k b A
  have feasible_q : sliceCol k b A∈feasible F A (v+2*a) :=
    ⟨col_member k hb A,fun i => (col_upper k b A i).trans (by linarith)⟩
  obtain ⟨W,cW,wit⟩ := projection_witnesses (convex_slice k b) (compact_slice k b) A (v+2*a) ⟨_,feasible_q⟩ k
  refine ⟨W∪support (sliceRow k b A),(Finset.card_union_le ..).trans (by have := row_sparse k b A; omega),?_⟩
  exact step_of_witness k hb A W wit

end
end GameUniqueness.EquilibriumCertificates.ThinGames
