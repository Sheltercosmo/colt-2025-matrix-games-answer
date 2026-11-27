import MatrixGames.EquilibriumCertificates.CommonAnswerRadius
import Mathlib.MeasureTheory.Function.Floor

/-! # A measurable certificate for an empirical confidence cube

Rounding the empirical board to an integer grid makes its set of possible
centers countable. A fixed witness per grid point gives a measurable decision
and recommendation, also when the protecting strategy pair is nonunique.
-/
namespace GameUniqueness.EquilibriumCertificates.CommonAnswer
open MeasureTheory Set AdaptiveExperiment
noncomputable section
variable {n m : ℕ}
abbrev Grid (n m : ℕ) := Fin n → Fin m → ℤ

def code (h : ℝ) (B : Fin n → Fin m → ℝ) : Grid n m :=
  fun i j => ⌊B i j / h⌋

def decode (h : ℝ) (z : Grid n m) (i : Fin n) (j : Fin m) := h*(z i j:ℝ)

theorem code_measurable (h : ℝ) : Measurable (code (n:=n) (m:=m) h) := by
  apply measurable_pi_lambda; intro i
  apply measurable_pi_lambda; intro j
  change Measurable (fun B : Fin n → Fin m → ℝ => ⌊B i j/h⌋)
  apply Measurable.floor
  fun_prop

theorem grid_error (B : Fin n → Fin m → ℝ) {h : ℝ} (hh : 0<h) :
    cube (decode h (code h B)) h B := by
  intro i j
  have lo := (le_div_iff₀ hh).mp (Int.floor_le (B i j/h))
  have hi := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (B i j/h))
  apply abs_le.mpr
  dsimp [decode,code]
  constructor <;> nlinarith

def passes (ε h : ℝ) (z : Grid n m) := ∃ x, protects (decode h z) ε (2*h) x

def candidate (ε h : ℝ) (z : Grid n m) : Answer n m := by
  classical
  exact if yes : passes ε h z then yes.choose else (0,0)

def passSet (ε h : ℝ) : Set (Fin n → Fin m → ℝ) := {B | passes ε h (code h B)}

theorem pass_measurable (ε h : ℝ) : MeasurableSet (passSet (n:=n) (m:=m) ε h) :=
  (code_measurable h) (Set.to_countable {z : Grid n m | passes ε h z}).measurableSet

theorem candidate_measurable (ε h : ℝ) :
    Measurable (fun B : Fin n → Fin m → ℝ => candidate ε h (code h B)) :=
  (measurable_of_countable (candidate ε h)).comp (code_measurable h)

theorem passed_cube_good (A B : Fin n → Fin m → ℝ) {h ε : ℝ} (hh : 0<h)
    (accepted : B∈passSet ε h) (accurate : cube B h A) :
    Good A ε (candidate ε h (code h B)).1 (candidate ε h (code h B)).2 := by
  change passes ε h (code h B) at accepted
  simp only [candidate,dif_pos accepted]
  apply accepted.choose_spec A
  intro i j
  exact (abs_sub_le (A i j) (B i j) _).trans (by linarith [accurate i j,grid_error B hh i j])

theorem pass_of_radius [Nontrivial (Fin n)] [NeZero n] [NeZero m]
    (A B : Fin n → Fin m → ℝ) {ε h s : ℝ} (he : 0<ε) (hh : 0<h)
    (close : cube A s B) (wide : 3*h+s≤radius A ε) : B∈passSet ε h := by
  obtain ⟨_,x,hx⟩ := radius_attained A he
  refine ⟨x,fun D hd => hx D (fun i j => ?_)⟩
  have g := grid_error B hh i j
  have h1 := abs_sub_le (D i j) (decode h (code h B) i j) (B i j)
  have h2 := abs_sub_le (D i j) (B i j) (A i j)
  rw [abs_sub_comm (B i j)] at g
  linarith [hd i j,close i j]

end
end GameUniqueness.EquilibriumCertificates.CommonAnswer
