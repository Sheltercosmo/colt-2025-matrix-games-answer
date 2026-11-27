import MatrixGames.SaddleUniquenessGeometry
import Mathlib.MeasureTheory.Constructions.Pi

/-! Constant games and the positive-probability obstruction to exact uniqueness. -/

open scoped BigOperators ENNReal
open MeasureTheory

namespace GameUniqueness

variable {R C : Type*} [Fintype R] [Fintype C]

/-- A pure strategy represented as a probability vector. -/
noncomputable def pureAction (r : R) : R → ℝ := by
  classical
  exact fun i => if i = r then 1 else 0

theorem isStrategy_pureAction (r : R) : IsStrategy (pureAction r) := by
  classical
  constructor
  · intro i
    by_cases h : i = r <;> simp [pureAction, h]
  · simp [pureAction]

omit [Fintype R] in
theorem pureAction_injective : Function.Injective (pureAction (R := R)) := by
  classical
  intro i j hij
  by_contra h
  have hh := congrFun hij i
  simp [pureAction, h] at hh

omit [Fintype R] in
theorem rowPay_const (a : ℝ) {q : C → ℝ} (hq : IsStrategy q) (i : R) :
    rowPay (fun (_ : R) (_ : C) => a) q i = a := by
  simp [rowPay, ← Finset.mul_sum, hq.2]

omit [Fintype C] in
theorem colPay_const (a : ℝ) {p : R → ℝ} (hp : IsStrategy p) (j : C) :
    colPay (fun (_ : R) (_ : C) => a) p j = a := by
  simp [colPay, ← Finset.sum_mul, hp.2]

omit [Fintype C] in
theorem rowOptimalAt_const (a : ℝ) {p : R → ℝ} (hp : IsStrategy p) :
    RowOptimalAt (fun (_ : R) (_ : C) => a) a p :=
  ⟨hp, fun j => (colPay_const a hp j).ge⟩

omit [Fintype R] in
theorem colOptimalAt_const (a : ℝ) {q : C → ℝ} (hq : IsStrategy q) :
    ColOptimalAt (fun (_ : R) (_ : C) => a) a q :=
  ⟨hq, fun i => (rowPay_const a hq i).le⟩

/-- No proposed game value gives two unique optimal strategies on a constant board
with two distinct row actions and a nonempty column action set. -/
theorem constant_not_bothUniqueAt (a v : ℝ) (i j : R) (hij : i ≠ j) (k : C) :
    ¬ BothUniqueAt (fun (_ : R) (_ : C) => a) v := by
  rintro ⟨⟨p, hp, huniq⟩, ⟨q, hq, _⟩⟩
  have hv₁ := hp.2 k
  have hv₂ := hq.2 i
  rw [colPay_const a hp.1 k] at hv₁
  rw [rowPay_const a hq.1 i] at hv₂
  have hv : v = a := le_antisymm hv₁ hv₂
  subst v
  have hi := huniq (pureAction i) (rowOptimalAt_const a (isStrategy_pureAction i))
  have hj := huniq (pureAction j) (rowOptimalAt_const a (isStrategy_pureAction j))
  exact hij (pureAction_injective (hi.trans hj.symm))

/-- Matrices are indexed by pairs so the product measure is the iid cell law. -/
def badBoards (n : ℕ) : Set ((Fin n × Fin n) → ℝ) :=
  {b | ¬ ∃ v : ℝ, BothUniqueAt (fun i j => b (i, j)) v}

theorem iid_bad_measure_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    μ ({a} : Set ℝ) ^ (n * n) ≤
      (Measure.pi fun _ : Fin n × Fin n => μ) (badBoards n) := by
  classical
  let E : Set ((Fin n × Fin n) → ℝ) :=
    Set.univ.pi (fun _ : Fin n × Fin n => ({a} : Set ℝ))
  have hprob : (Measure.pi fun _ : Fin n × Fin n => μ) E =
      μ ({a} : Set ℝ) ^ (n * n) := by
    rw [show E = Set.univ.pi (fun _ : Fin n × Fin n => ({a} : Set ℝ)) from rfl,
      Measure.pi_pi]
    simp
  rw [← hprob]
  apply measure_mono
  intro b hb
  have hentry (u : Fin n × Fin n) : b u = a :=
    hb u (Set.mem_univ u)
  have hconst : b = fun _ => a := funext hentry
  subst b
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro e
    have h := congrArg Fin.val e
    change 0 = 1 at h
    omega
  rintro ⟨v, hv⟩
  exact constant_not_bothUniqueAt a v i j hij i hv

theorem iid_atom_prevents_ae_uniqueness (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) (ha : 0 < μ ({a} : Set ℝ)) {n : ℕ} (hn : 2 ≤ n) :
    0 < (Measure.pi fun _ : Fin n × Fin n => μ) (badBoards n) :=
  lt_of_lt_of_le (pos_iff_ne_zero.mpr (pow_ne_zero _ ha.ne')) (iid_bad_measure_lower μ a hn)

theorem iid_ae_uniqueness_implies_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ᵐ b ∂(Measure.pi fun _ : Fin n × Fin n => μ),
      ∃ v, BothUniqueAt (fun i j => b (i, j)) v) : NoAtoms μ := by
  constructor
  intro a
  by_contra hne
  have hpos := iid_atom_prevents_ae_uniqueness μ a (pos_iff_ne_zero.mpr hne) hn
  exact hpos.ne' (ae_iff.mp h)

/-- One constant row and two constant columns already force a nonunique optimum. -/
theorem cross_not_bothUniqueAt {A : R → C → ℝ} (a v : ℝ) (i : R)
    (j k : C) (hjk : j ≠ k) (hr : ∀ l, A i l = a)
    (hcj : ∀ h, A h j = a) (hck : ∀ h, A h k = a) : ¬ BothUniqueAt A v := by
  classical
  rintro ⟨⟨p, hp, _⟩, ⟨q, hq, huniq⟩⟩
  have h₁ := hp.2 j
  have h₂ := hq.2 i
  have hpj : colPay A p j = a := by
    simp [colPay, hcj, ← Finset.sum_mul, hp.1.2]
  have hqi : rowPay A q i = a := by
    simp [rowPay, hr, ← Finset.mul_sum, hq.1.2]
  rw [hpj] at h₁
  rw [hqi] at h₂
  have hv := le_antisymm h₁ h₂
  subst v
  have opt (l : C) (hl : ∀ h, A h l = a) : ColOptimalAt A a (pureAction l) := by
    refine ⟨isStrategy_pureAction l, fun h => ?_⟩
    simp [rowPay, pureAction, mul_ite, hl]
  exact hjk (pureAction_injective ((huniq _ (opt j hcj)).trans (huniq _ (opt k hck)).symm))

/-- A dimension-linear exponent valid for every atom of every iid real cell law. -/
theorem iid_cross_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ)
    {n : ℕ} (hn : 2 ≤ n) :
    μ ({a} : Set ℝ) ^ (3 * n - 2) ≤
      (Measure.pi fun _ : Fin n × Fin n => μ) (badBoards n) := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro e
    have h := congrArg Fin.val e
    change 0 = 1 at h
    omega
  let L : Finset (Fin n × Fin n) := ({i} : Finset (Fin n)) ×ˢ Finset.univ
  let K : Finset (Fin n × Fin n) := (Finset.univ.erase i) ×ˢ ({i, j} : Finset (Fin n))
  let S := L ∪ K
  have hdis : Disjoint L K := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hx hx'
    have hx₁ : x = i := by simpa [L, eq_comm] using hx
    have hx₂ := (Finset.mem_product.mp hx').1
    exact (Finset.mem_erase.mp hx₂).1 hx₁
  have hcard : S.card = 3 * n - 2 := by
    rw [show S = L ∪ K from rfl, Finset.card_union_of_disjoint hdis]
    simp [L, K, hij, Finset.card_erase_of_mem]
    omega
  let sides := fun u : Fin n × Fin n => if u ∈ S then ({a} : Set ℝ) else Set.univ
  let E := Set.univ.pi sides
  have hprod : (Measure.pi fun _ : Fin n × Fin n => μ) E =
      μ ({a} : Set ℝ) ^ (3 * n - 2) := by
    change (Measure.pi fun _ : Fin n × Fin n => μ) (Set.univ.pi sides) = _
    rw [Measure.pi_pi]
    have hw (u : Fin n × Fin n) : μ (sides u) = if u ∈ S then μ {a} else 1 := by
      by_cases h : u ∈ S <;> simp [sides, h]
    simp_rw [hw]
    rw [Finset.prod_ite]
    have hfilter : (Finset.univ.filter (fun u : Fin n × Fin n => u ∈ S)) = S := by
      ext u
      simp
    simp [hfilter, hcard]
  rw [← hprod]
  apply measure_mono
  intro b hb
  have hcell (u : Fin n × Fin n) (hu : u ∈ S) : b u = a := by
    have hbu : b u ∈ sides u := hb u (Set.mem_univ u)
    simpa [sides, hu] using hbu
  have hr (y : Fin n) : b (i, y) = a := by
    apply hcell
    simp [S, L]
  have hc (x y : Fin n) (hy : y ∈ ({i, j} : Finset (Fin n))) : b (x, y) = a := by
    by_cases hx : x = i
    · simpa only [hx] using hr y
    · apply hcell
      apply Finset.mem_union_right
      exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, hy⟩
  rintro ⟨v, hv⟩
  exact cross_not_bothUniqueAt (A := fun x y => b (x, y)) a v i i j hij hr
    (fun x => hc x i (by simp)) (fun x => hc x j (by simp)) hv

end GameUniqueness
