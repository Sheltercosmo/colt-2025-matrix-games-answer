import MatrixGames.EquilibriumCertificates.StrictSignTraces
import MatrixGames.EquilibriumCertificates.UnilateralDesign

/-! Polynomial growth of equilibrium error labels on arbitrary finite lists of reports. -/
namespace GameUniqueness.EquilibriumCertificates.ReportLottery
open _root_.EquilibriumCertificates Finset
open scoped BigOperators
noncomputable section
variable {X : Type*} [Fintype X] {n m : ℕ}
abbrev Report (n m : ℕ) := (Fin n → ℝ) × (Fin m → ℝ)
abbrev Action (n m : ℕ) := Fin n ⊕ Fin m
abbrev Coordinate (n m : ℕ) := Option (Fin n × Fin m)

def coefficients (p : Report n m) (ε : ℝ) (a : Action n m) : Coordinate n m → ℝ
  | none => -ε
  | some z => a.elim (fun i => rowDeviation p.1 p.2 i z) (fun j => colDeviation p.1 p.2 j z)

def boardVector (A : Fin n → Fin m → ℝ) : Coordinate n m → ℝ
  | none => 1
  | some (i,j) => A i j

open Classical in
def errorMask (r : X → Report n m) (A : Fin n → Fin m → ℝ) (ε : ℝ) :=
  univ.filter fun x => ¬Good A ε (r x).1 (r x).2

open Classical in
def errorTraces (r : X → Report n m) (ε : ℝ) : Finset (Finset X) :=
  univ.filter fun s => ∃ A, errorMask r A ε = s

def tests (r : X → Report n m) (ε : ℝ) (z : X × Action n m) :=
  coefficients (r z.1) ε z.2

open Classical in
def decode (r : X → Report n m) (p : Finset (X × Action n m)) : Finset X :=
  univ.filter fun x => ¬(IsStrategy (r x).1 ∧ IsStrategy (r x).2) ∨ ∃ a, (x,a) ∈ p

theorem decode_board (r : X → Report n m) (ε : ℝ) (A : Fin n → Fin m → ℝ) :
    decode r (SignTraces.mask (tests r ε) (boardVector A)) = errorMask r A ε := by
  classical
  ext x
  have eqr (i : Fin n) : (∑ j, coefficients (r x) ε (.inl i) j*boardVector A j) =
      -ε + (rowPay A (r x).2 i-baseline A (r x).1 (r x).2) := by
    rw [Fintype.sum_option]
    change -ε*1 + deviationGain (rowDeviation _ _ _) (Function.uncurry A)=_
    rw [mul_one,rowDeviation_gain]
  have eqc (j : Fin m) : (∑ k, coefficients (r x) ε (.inr j) k*boardVector A k) =
      -ε + (baseline A (r x).1 (r x).2-colPay A (r x).1 j) := by
    rw [Fintype.sum_option]
    change -ε*1 + deviationGain (colDeviation _ _ _) (Function.uncurry A)=_
    rw [mul_one,colDeviation_gain]
  simp only [decode,errorMask,Good,SignTraces.mask,tests,mem_filter,mem_univ,true_and,Sum.exists,eqr,eqc]
  simp only [not_and_or,not_forall,not_le]
  constructor
  · rintro ((h|h)|(⟨i,h⟩|⟨j,h⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i,by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j,by linarith⟩))
  · rintro (h|h|h|h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · obtain ⟨i,h⟩ := h; exact Or.inr (Or.inl ⟨i,by linarith⟩)
    · obtain ⟨j,h⟩ := h; exact Or.inr (Or.inr ⟨j,by linarith⟩)

/-- The class indexed by all real boards induces polynomially many error vectors,
even when the listed reports contain ties, repetitions, or malformed strategies. -/
theorem error_growth (r : X → Report n m) (ε : ℝ) :
    (errorTraces r ε).card ≤ (Fintype.card X*(n+m)+1)^(n*m+1) := by
  classical
  have sub : errorTraces r ε ⊆ (SignTraces.traces (tests r ε)).image (decode r) := by
    intro s hs
    obtain ⟨A,rfl⟩ := (mem_filter.mp hs).2
    exact mem_image.mpr ⟨_,SignTraces.mask_mem _ _,decode_board r ε A⟩
  refine ((card_le_card sub).trans card_image_le).trans ?_
  simpa [Action,Coordinate,Fintype.card_option] using SignTraces.polynomial_growth (tests r ε)

end
end GameUniqueness.EquilibriumCertificates.ReportLottery
