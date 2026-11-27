import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! # Rationalizing finite mixture weights by merging their remainders

Round each atom weight down to a multiple of 1/J. Assign all leftover
mass to its own conditional mean. The resulting weights are rational, the
mean is unchanged, and no exponential moment increases. The explicitly
moved mass costs at most twice the support radius times the number of
original atoms divided by J.
-/

namespace GameUniqueness.EquilibriumCertificates.RationalWeights
open Finset Real Set
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def kept (J : ℕ) (p : I→ℝ) (i : I) : ℚ := (⌊(J:ℝ)*p i⌋₊:ℚ)/J
def spare (J : ℕ) (p : I→ℝ) : ℚ := 1-∑ i,kept J p i
def lost (J : ℕ) (p : I→ℝ) (i : I) := p i-(kept J p i:ℝ)
def barycenter (J : ℕ) (p x : I→ℝ) := (∑ i,lost J p i*x i)/(spare J p:ℝ)

omit [Fintype I] in
theorem kept_bounds {J : ℕ} (jp : 0<J) {p : I→ℝ} (nn : ∀ i,0≤p i) (i : I) :
    0≤kept J p i ∧ lost J p i∈Icc 0 (1/(J:ℝ)) := by
  have j : (0:ℝ)<J := by exact_mod_cast jp
  have fl := Nat.floor_le (mul_nonneg j.le (nn i))
  have fu := Nat.lt_floor_add_one ((J:ℝ)*p i)
  refine ⟨by unfold kept; positivity,?_⟩
  simp only [lost,kept,Rat.cast_div,Rat.cast_natCast,Set.mem_Icc]
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ j).mpr; linarith
  · apply (le_div_iff₀ j).mpr
    rw [sub_mul,div_mul_cancel₀ _ j.ne']; linarith

theorem lost_total (J : ℕ) {p : I→ℝ} (total : ∑ i,p i=1) :
    ∑ i,lost J p i=(spare J p:ℝ) := by
  simp [lost,spare,sum_sub_distrib,total]

theorem spare_bounds {J : ℕ} (jp : 0<J) {p : I→ℝ} (nn : ∀ i,0≤p i)
    (total : ∑ i,p i=1) : 0≤(spare J p:ℝ) ∧ (spare J p:ℝ)≤Fintype.card I/(J:ℝ) := by
  rw [←lost_total J total]
  exact ⟨sum_nonneg fun i _ => (kept_bounds jp nn i).2.1,
    (sum_le_sum fun i _ => (kept_bounds jp nn i).2.2).trans_eq (by simp [div_eq_mul_inv])⟩

private theorem empty_loss {J : ℕ} (jp : 0<J) {p : I→ℝ} (nn : ∀ i,0≤p i)
    (total : ∑ i,p i=1) (empty : (spare J p:ℝ)=0) (i : I) : lost J p i=0 := by
  have z := (single_le_sum (f:=lost J p) (fun a _ => (kept_bounds jp nn a).2.1) (mem_univ i)).trans_eq (lost_total J total)
  exact le_antisymm (z.trans_eq empty) (kept_bounds jp nn i).2.1

theorem merged_mean {J : ℕ} (jp : 0<J) {p : I→ℝ} (nn : ∀ i,0≤p i)
    (total : ∑ i,p i=1) (x : I→ℝ) :
    (∑ i,(kept J p i:ℝ)*x i)+(spare J p:ℝ)*barycenter J p x=∑ i,p i*x i := by
  have mass : (spare J p:ℝ)*barycenter J p x=∑ i,lost J p i*x i := by
    by_cases h : (spare J p:ℝ)=0
    · simp only [h,zero_mul,empty_loss jp nn total h,Finset.sum_const_zero]
    · dsimp [barycenter]; field_simp
  rw [mass,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by dsimp [lost]; ring

theorem merged_mgf {J : ℕ} (jp : 0<J) {p : I→ℝ} (nn : ∀ i,0≤p i)
    (total : ∑ i,p i=1) (x : I→ℝ) (t : ℝ) :
    (∑ i,(kept J p i:ℝ)*exp (t*x i))+(spare J p:ℝ)*exp (t*barycenter J p x)≤
      ∑ i,p i*exp (t*x i) := by
  have lostpos i := (kept_bounds jp nn i).2.1
  have part : (spare J p:ℝ)*exp (t*barycenter J p x)≤∑ i,lost J p i*exp (t*x i) := by
    rcases (spare_bounds jp nn total).1.eq_or_lt with h|pos
    · simp [←h,empty_loss jp nn total h.symm]
    let a i := lost J p i/(spare J p:ℝ)
    have non i : 0≤a i := div_nonneg (lostpos i) pos.le
    have full : ∑ i,a i=1 := by simp only [a,←sum_div,lost_total J total,div_self pos.ne']
    have je := convexOn_exp.map_sum_le (p:=fun i => t*x i) (fun i _ => non i) full (fun _ _ => mem_univ _)
    simp only [smul_eq_mul] at je
    have lhs : ∑ i,a i*(t*x i)=t*barycenter J p x := by
      unfold barycenter
      simp only [div_eq_mul_inv,mul_sum,sum_mul,a]
      exact sum_congr rfl fun _ _ => by ring
    rw [lhs] at je
    rw [mul_comm (spare J p:ℝ)]
    apply (le_div_iff₀ pos).mp
    dsimp only [a] at je
    refine je.trans_eq ?_
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  refine (add_le_add_left part _).trans_eq ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by dsimp [lost]; ring

theorem merged_transport {J : ℕ} (jp : 0<J) {p : I→ℝ} (nn : ∀ i,0≤p i)
    (total : ∑ i,p i=1) (x : I→ℝ) {B : ℝ} (bp : 0≤B) (bounded : ∀ i,|x i|≤B) :
    ∑ i,lost J p i*|x i-barycenter J p x|≤2*B*Fintype.card I/J := by
  have ctr : |barycenter J p x|≤B := by
    rcases (spare_bounds jp nn total).1.eq_or_lt with h|pos
    · simp [barycenter,←h,bp]
    rw [barycenter,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i,lost J p i*B := sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (kept_bounds jp nn i).2.1]
        exact mul_le_mul_of_nonneg_left (bounded i) (kept_bounds jp nn i).2.1
      _ = _ := by rw [←sum_mul,lost_total J total,mul_comm]
  have displacement i : |x i-barycenter J p x|≤2*B := (abs_sub _ _).trans (by linarith [bounded i])
  calc
    _ ≤ ∑ i,lost J p i*(2*B) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (displacement i) (kept_bounds jp nn i).2.1
    _ = 2*B*(spare J p:ℝ) := by rw [←sum_mul,lost_total J total,mul_comm]
    _ ≤ 2*B*(Fintype.card I/(J:ℝ)) := mul_le_mul_of_nonneg_left (spare_bounds jp nn total).2 (by positivity)
    _ = _ := by ring

end
end GameUniqueness.EquilibriumCertificates.RationalWeights
