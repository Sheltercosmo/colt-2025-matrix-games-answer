import MatrixGames.EquilibriumCertificates.FiniteNoiseScaleTest
import MatrixGames.EquilibriumCertificates.RationalExponentialBounds

/-! # A rational moment-generating function test

One-sided rational enclosures can accept every law at an inner proxy and
certify the larger proxy used by a finite tilt mesh. The tolerance scales
quadratically with the tilt, and the zero tilt is checked by normalization.
-/

namespace GameUniqueness.EquilibriumCertificates.RationalNoiseScreen
open Finset Real FiniteNoiseScale RationalExponential
open scoped BigOperators
variable {I : Type*} [Fintype I]

def test (p x : I→ℚ) (s g q : ℚ) : Bool :=
  let tol := g*q^2/16
  decide (q=0 ∨ (∑ i,p i*(enclosure (q*x i) tol).2) ≤
    (enclosure ((s+g)*q^2/2) tol).1)

def grid (T h : ℚ) : Finset ℚ := (Icc ⌊-T/h⌋ ⌊T/h⌋).image (fun z : ℤ => (z:ℚ)*h)

theorem grid_covers {T h : ℚ} (hp : 0<h) {t : ℝ} (bd : |t|≤T) :
    ∃ q∈grid T h, |t-(q:ℝ)|≤h := by
  let j := ⌊t/(h:ℝ)⌋
  have pos : 0<(h:ℝ) := by exact_mod_cast hp
  have e := abs_le.mp bd
  have jl : ⌊-T/h⌋≤j := by
    rw [←Rat.floor_cast (α:=ℝ)]
    push_cast
    exact Int.floor_mono ((div_le_div_iff_of_pos_right pos).mpr e.1)
  have ju : j≤⌊T/h⌋ := by
    rw [←Rat.floor_cast (α:=ℝ)]
    push_cast
    exact Int.floor_mono ((div_le_div_iff_of_pos_right pos).mpr e.2)
  refine ⟨(j:ℚ)*h,mem_image.mpr ⟨j,mem_Icc.mpr ⟨jl,ju⟩,rfl⟩,?_⟩
  have lo := (le_div_iff₀ pos).mp (Int.floor_le (t/(h:ℝ)))
  have hi := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one (t/(h:ℝ)))
  change (j:ℝ)*h≤t at lo
  change t<((j:ℝ)+1)*h at hi
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith

theorem test_sound {p x : I→ℚ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1)
    {s g q : ℚ} (gp : 0<g) (pass : test p x s g q=true) :
    moment (fun i => (p i:ℝ)) (fun i => (x i:ℝ)) q ≤ exp (((s+g:ℚ):ℝ)*(q:ℝ)^2/2) := by
  have f : (∑ i,(p i:ℝ))=1 := by exact_mod_cast full
  by_cases z : q=0
  · simp [z,moment,f]
  let e := g*q^2/16
  have ep : 0<e := by dsimp [e]; positivity
  have ok := of_decide_eq_true pass
  change q=0 ∨ _ at ok
  have b := ok.resolve_left z
  have b' := Rat.cast_le (K:=ℝ) |>.mpr b
  push_cast at b' ⊢
  unfold moment
  calc
    _ ≤ ∑ i,(p i:ℝ)*((enclosure (q*x i) e).2:ℝ) := sum_le_sum fun i _ => by
      have hi := (enclosure_correct (q*x i) ep).2.1
      push_cast at hi
      exact mul_le_mul_of_nonneg_left hi (show 0≤(p i:ℝ) by exact_mod_cast nn i)
    _ ≤ _ := b'
    _ ≤ _ := by
      have lo := (enclosure_correct ((s+g)*q^2/2) ep).1
      push_cast at lo
      exact lo

theorem test_complete {p x : I→ℚ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1)
    {s g q : ℚ} (sp : 0≤s) (gp : 0<g)
    (inner : moment (fun i => (p i:ℝ)) (fun i => (x i:ℝ)) q≤exp ((s:ℝ)*(q:ℝ)^2/2)) :
    test p x s g q=true := by
  apply decide_eq_true
  by_cases z : q=0
  · exact Or.inl z
  right
  let e := g*q^2/16
  have ep : 0<e := by dsimp [e]; positivity
  let a := (s:ℝ)*(q:ℝ)^2/2
  let d := (g:ℝ)*(q:ℝ)^2/2
  have ap : 0≤a := by dsimp [a]; positivity
  have dp : 0≤d := by dsimp [d]; positivity
  have extra : exp a + d ≤ exp (a+d) := by
    rw [exp_add]
    have high := mul_le_mul_of_nonneg_left (add_one_le_exp d) (exp_pos a).le
    have ad := mul_le_mul_of_nonneg_right (one_le_exp ap) dp
    nlinarith
  have f : (∑ i,(p i:ℝ))=1 := by exact_mod_cast full
  have upper : (∑ i,(p i:ℝ)*((enclosure (q*x i) e).2:ℝ)) ≤ moment (fun i => (p i:ℝ)) (fun i => (x i:ℝ)) q + (e:ℝ) := by
    calc
      _ ≤ ∑ i,(p i:ℝ)*(exp ((q:ℝ)*(x i:ℝ))+(e:ℝ)) := sum_le_sum fun i _ => by
        have c := enclosure_correct (q*x i) ep
        have w := Rat.cast_le (K:=ℝ) |>.mpr c.2.2
        push_cast at w
        have low := c.1
        push_cast at low
        exact mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast nn i)
      _ = _ := by simp [mul_add,sum_add_distrib,←sum_mul,f,moment]
  have c := enclosure_correct ((s+g)*q^2/2) ep
  have width := Rat.cast_le (K:=ℝ) |>.mpr c.2.2
  push_cast at width
  have upperR := c.2.1
  push_cast at upperR
  rw [show ((s:ℝ)+g)*(q:ℝ)^2/2 = a+d by dsimp [a,d]; ring] at upperR
  apply Rat.cast_le (K:=ℝ) |>.mp
  push_cast
  have slack : 2*(e:ℝ)≤d := by
    have w : (0:ℝ)≤(g:ℝ)*(q:ℝ)^2 := by positivity
    dsimp [e,d]; push_cast; linarith only [w]
  change _ ≤ exp a at inner
  linarith only [upper,inner,extra,width,upperR,slack]

end GameUniqueness.EquilibriumCertificates.RationalNoiseScreen
