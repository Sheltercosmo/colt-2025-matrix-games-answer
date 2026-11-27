import MatrixGames.EquilibriumCertificates.FiniteOracleSandwich

/-! # Choosing a rational center for a Cauchy-oracle target

One extra bin on each side protects the reference overflow budget. A
single prescribed rational accuracy also controls the shift of the
finite optimization's bounded objective.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Function ObservationBins OracleBudget
open scoped ENNReal NNReal
noncomputable section
variable {n m H : ℕ}

theorem enlarge_window {h : ℝ} (hp : 0<h) (J : ℕ) {o a x : ℝ} (near : |a-o|≤h)
    (inside : index a h x ∈ window J) : index o h x∈window (J+1) := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp inside
  change -(J:ℤ) ≤ ⌊(x-a)/h⌋ at lo
  change ⌊(x-a)/h⌋ ≤ (J:ℤ) at hi
  have low := (le_div_iff₀ hp).mp (Int.le_floor.mp lo)
  have high := (div_lt_iff₀ hp).mp (Int.floor_le_iff.mp hi)
  obtain ⟨cl,ch⟩ := abs_le.mp near
  refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ((le_div_iff₀ hp).mpr ?_),Int.floor_le_iff.mpr ((div_lt_iff₀ hp).mpr ?_)⟩
  · push_cast at *; linarith
  · push_cast at *; linarith

theorem outside_near_center (o a : Cell n m→ℝ) {h : ℝ} (hp : 0<h) (J : ℕ) (near : ∀ i,|a i-o i|≤h) :
    outside (H:=H) (window (J+1)) o h ⊆ outside (window J) a h := by
  rintro w ⟨i,key⟩
  exact ⟨i,fun inside => key (enlarge_window hp J (near i.2) inside)⟩

end

def centerTolerance (g : Plan) (n m : ℕ) (e : ℚ) :=
  min g.h (g.r*e/(((g.horizon+sweepLength n m g.backup:ℕ)+1:ℚ)*((g.horizon*n*m:ℕ)+1:ℚ)))

def centerLevel (g : Plan) (n m : ℕ) (e : ℚ) := ⌈1/(centerTolerance g n m e)⌉₊+1

/-- An oracle supplies rational matrices with a specified approximation modulus. -/
structure CauchyBoard (A : Fin n→Fin m→ℝ) where
  read : ℕ→Fin n→Fin m→ℚ
  accurate : ∀ k i j, |A i j - (read k i j:ℝ)|≤1/((k:ℝ)+1)

def rationalCenter {A : Fin n→Fin m→ℝ} (b : CauchyBoard A) (g : Plan) (e : ℚ) :=
  b.read (centerLevel g n m e)

theorem center_spec (g : Plan) (n m : ℕ) {e : ℚ} (ep : 0<e) (rp : 0<g.r) (hp : 0<g.h) :
    let κ := centerTolerance g n m e
    0<κ ∧ κ≤g.h ∧ 1/((centerLevel g n m e:ℚ)+1)≤κ ∧
    ((g.horizon+sweepLength n m g.backup:ℕ):ℚ)*(((g.horizon*n*m:ℕ):ℚ)*(κ/(2*g.r)))≤e := by
  let C : ℚ := (g.horizon+sweepLength n m g.backup:ℕ)
  let K : ℚ := (g.horizon*n*m:ℕ)
  let κ := centerTolerance g n m e
  have cn : 0≤C := Nat.cast_nonneg _
  have kn : 0≤K := Nat.cast_nonneg _
  have pos : 0<κ := lt_min hp (by positivity)
  have unit : 1/κ ≤ (centerLevel g n m e:ℚ)+1 :=
    (Nat.le_ceil _).trans (by unfold centerLevel; push_cast; linarith)
  have bound : κ ≤ g.r*e/((C+1)*(K+1)) := min_le_right ..
  have more : (C*K)*κ ≤ κ*((C+1)*(K+1)) := by
    rw [mul_comm (C*K)]; gcongr <;> linarith
  refine ⟨pos,min_le_left ..,(div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · simpa only [mul_comm] using (div_le_iff₀ pos).mp unit
  · change C*(K*(κ/(2*g.r)))≤e
    rw [←mul_div_assoc,←mul_div_assoc,←mul_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [more.trans ((le_div_iff₀ (by positivity)).mp bound),mul_nonneg rp.le ep.le]

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
