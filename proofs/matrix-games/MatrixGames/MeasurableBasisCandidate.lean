import MatrixGames.OptimalVertexBasis
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! A Borel candidate computed solely from the entries of a selected square basis. -/
namespace GameUniqueness
open Matrix
open scoped BigOperators

variable {I J : Type*} [Fintype J]

def coreMatrix (e : J ≃ I) (b : I × J → ℝ) : Matrix (Option J) (Option J) ℝ
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some i, some j => b (e i, j)

noncomputable def coreCandidate (e : J ≃ I) (b : I × J → ℝ) : Option J → ℝ := by
  classical
  let D := coreMatrix e b
  exact fun k => D.cramer (Pi.single none 1) k / D.det

theorem coreCandidate_measurable (e : J ≃ I) : Measurable (coreCandidate e) := by
  classical
  letI : Fintype I := Fintype.ofEquiv J e
  have hc : Continuous (coreMatrix (I := I) (J := J) e) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    cases i <;> cases j <;> first | exact continuous_const | exact continuous_apply _
  apply measurable_pi_iff.mpr
  intro k
  apply Measurable.div _ hc.matrix_det.measurable
  simp only [Matrix.cramer_apply]
  apply Continuous.measurable
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : j = k
  · simpa [Matrix.updateCol_apply, h] using (continuous_const :
      Continuous (fun _ : I × J → ℝ => (Pi.single none 1 : Option J → ℝ) i))
  · simpa [Matrix.updateCol_apply, h] using hc.matrix_elem i j

theorem coreCandidate_recovers (e : J ≃ I) (b : I × J → ℝ) (x : Option J → ℝ)
    (hinj : Function.Injective (coreMatrix e b).mulVec)
    (hx : (coreMatrix e b).mulVec x = fun i => i.elim 1 (fun _ => 0)) :
    coreCandidate e b = x := by
  classical
  let D := coreMatrix e b
  let r : Option J → ℝ := Pi.single none 1
  have h : D.mulVec x = r := by
    rw [show D.mulVec x = _ from hx]
    funext i
    cases i <;> simp [r]
  have hunit := (Matrix.isUnit_iff_isUnit_det D).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  have hd : D.det ≠ 0 := isUnit_iff_ne_zero.mp hunit
  have h' : D.cramer r = D.det • x := hinj (by rw [D.mulVec_cramer, Matrix.mulVec_smul, h])
  funext k
  apply (div_eq_iff hd).mpr
  simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun h' k

variable {R C : Type*} [Fintype R] [Fintype C]

/-- One deterministic ordering per pair of masks. No permutations enter the
candidate count; the cardinality proof is propositionally irrelevant. -/
noncomputable def coreOrder (I : Finset R) (J : Finset C) (h : I.card = J.card) : J ≃ I :=
  Fintype.equivOfCardEq (by simpa using h.symm)

/-- On every board a true vertex has an actual basis whose Borel candidate
recovers the common value and every positive strategy coordinate exactly. -/
theorem optimal_vertex_is_candidate {A : R → C → ℝ} {v : ℝ} {p : R → ℝ} {q : C → ℝ}
    (hp : RowOptimalAt A v p) (hq : IsVertex (ColOptimalAt A v) q) :
    ∃ (I : Finset R) (h : I.card = (support q).card), I ⊆ tightRows A v q ∧
      coreCandidate (coreOrder I (support q) h) (fun x => A x.1 x.2) =
        fun k => k.elim v (fun j => q j) := by
  classical
  obtain ⟨I, hI, hcard, hinj⟩ := optimal_vertex_square_basis hp hq
  let J := support q
  let e : J ≃ I := coreOrder I J hcard
  let b : I × J → ℝ := fun x => A x.1 x.2
  have transfer (x : Option J → ℝ) (i : Option J) :
      (coreMatrix e b).mulVec x i = (bordered A I J).mulVec x (i.map e) := by
    cases i <;> simp [b, coreMatrix, bordered, Matrix.mulVec, dotProduct, Fintype.sum_option]
  have hinj' : Function.Injective (coreMatrix e b).mulVec := by
    intro x y hh
    apply hinj
    funext i
    cases i with
    | none => exact (transfer x none).symm.trans ((congrFun hh none).trans (transfer y none))
    | some i =>
      simpa using (transfer x (some (e.symm i))).symm.trans
        ((congrFun hh _).trans (transfer y (some (e.symm i))))
  have hsum (f : C → ℝ) : (∑ j : J, f j * q j) = ∑ j, f j * q j := calc
    _ = ∑ j ∈ J, f j * q j := by rw [← Finset.sum_attach J, Finset.attach_eq_univ]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
      have hz : q j = 0 := le_antisymm (le_of_not_gt fun h =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hq.1.1.1 j)
      simp [hz]
  refine ⟨I, hcard, hI, coreCandidate_recovers e b _ hinj' ?_⟩
  funext i
  cases i with
  | none =>
    simpa [b, coreMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option, hq.1.1.2] using
      (hsum (fun _ => 1))
  | some i =>
    have ht : rowPay A q (e i) = v := (Finset.mem_filter.mp (hI (e i).property)).2
    have heq := (hsum (A (e i))).trans ht
    change (∑ k : Option J, coreMatrix e b (some i) k * k.elim v (fun j => q j)) = 0
    rw [Fintype.sum_option]
    change (-1 : ℝ) * v + ∑ j : J, A (e i) j * q j = 0
    rw [heq]
    ring

end GameUniqueness
