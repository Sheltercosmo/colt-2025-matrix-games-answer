import MatrixGames.EquilibriumCertificates.RationalNoiseAtoms
import MatrixGames.EquilibriumCertificates.BoundedNoiseBins

/-! # An enumerable collection of admissible rational noise laws

A table gives integer mass numerators with common denominator and integer
lattice sites. A finite rational screen examines every table. Its output
is scaled by a known rational factor so that every retained table defines
a centered probability law satisfying the original variance proxy.
-/
namespace GameUniqueness.EquilibriumCertificates.NoiseTables
open MeasureTheory ProbabilityTheory Finset Real RationalNoiseScreen RationalNoiseAtoms BoundedNoiseBins
open scoped BigOperators NNReal ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Code (I : Type*) (J : ℕ) (B h : ℚ) :=
  (I→Fin (J+1)) × (I→Index B h)

def mass {J : ℕ} {B h : ℚ} (d : Code I J B h) (i : I) : ℚ := (d.1 i:ℕ)/(J:ℚ)
def point {J : ℕ} {B h : ℚ} (d : Code I J B h) (η : ℚ) :=
  calibrated (mass d) η h (fun i => (d.2 i:ℤ))
def factor (η h : ℚ) := η/(η+h)
def gap (η h : ℚ) := ((η+h)^2-η^2)/2
def output {J : ℕ} {B h : ℚ} (d : Code I J B h) (η : ℚ) (i : I) :=
  factor η h * point d η i

def candidates (I : Type*) [Fintype I] [DecidableEq I] (J : ℕ) (B η h : ℚ) :
    Finset (Code I J B h) :=
  univ.filter fun d => (∑ i,mass d i)=1 ∧ (∀ i,|point d η i|≤B+h) ∧
    accepts (mass d) (point d η) (B+h) (η^2) (gap η h)=true

theorem gap_pos {η h : ℚ} (ep : 0<η) (hp : 0<h) : 0<gap η h := by
  unfold gap; nlinarith [mul_pos ep hp,sq_pos_of_pos hp]

theorem factor_bounds {η h : ℚ} (ep : 0<η) (hp : 0<h) : 0<factor η h ∧ factor η h≤1 := by
  unfold factor
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem sound {J : ℕ} {B η h : ℚ} (bp : 0≤B) (ep : 0<η) (hp : 0<h)
    {d : Code I J B h} (hd : d∈candidates I J B η h) :
    IsProbabilityMeasure (law (mass d) (output d η)) ∧
    (∫ x : ℝ,x ∂law (mass d) (output d η))=0 ∧
    HasSubgaussianMGF id (BlockContrast.sqNN (η:ℝ)) (law (mass d) (output d η)) := by
  have nn (i : I) : 0≤mass d i := by unfold mass; positivity
  obtain ⟨full,bound,pass⟩ := (mem_filter.mp hd).2
  have mean : ∑ i,mass d i*point d η i=0 := calibrated_center full η h _
  refine ⟨law_probability nn full,?_,?_⟩
  · rw [law_integral _ _ nn]
    have zero : ∑ i,mass d i*output d η i=0 := by
      calc
        _ = factor η h * ∑ i,mass d i*point d η i := by
          rw [mul_sum]; exact sum_congr rfl (fun _ _ => by unfold output; ring)
        _ = 0 := by rw [mean,mul_zero]
    exact_mod_cast zero
  · apply (law_proxy_iff _ _ nn _).mpr
    intro t
    let k := (factor η h:ℝ)
    have b := accepted_proxy nn full mean (add_nonneg bp hp.le) (sq_nonneg η) (gap_pos ep hp) bound pass (t*k)
    have eq : (((η^2+2*gap η h:ℚ):ℝ))*(t*k)^2/2=(η:ℝ)^2*t^2/2 := by
      dsimp [k,factor,gap]; push_cast
      field_simp [show (η:ℝ)+h≠0 by positivity]; ring
    rw [eq] at b
    apply le_trans _ b
    unfold FiniteNoiseScale.moment
    apply sum_le_sum
    intro i _
    change (mass d i:ℝ)*exp (t*(output d η i:ℝ))≤(mass d i:ℝ)*exp ((t*k)*(point d η i:ℝ))
    simp [output,k,mul_assoc]

set_option maxHeartbeats 1500000 in
theorem mem_of_proxy {J : ℕ} {B η h : ℚ} (ep : 0<η) (hp : 0<h)
    {d : Code I J B h} (full : ∑ i,mass d i=1) (bounded : ∀ i,|point d η i|≤B+h)
    (sg : HasSubgaussianMGF id (BlockContrast.sqNN (η:ℝ)) (law (mass d) (point d η))) :
    d∈candidates I J B η h := by
  have nn (i : I) : 0≤mass d i := by unfold mass; positivity
  have sv : ((η^2:ℚ):ℝ)=(η:ℝ)^2 := by norm_cast
  have eq : (⟨((η^2:ℚ):ℝ),by positivity⟩:ℝ≥0)=BlockContrast.sqNN (η:ℝ) := by apply NNReal.eq; exact sv
  have orig : HasSubgaussianMGF id (⟨((η^2:ℚ):ℝ),by positivity⟩:ℝ≥0) (law (mass d) (point d η)) := eq.symm ▸ sg
  have v := variance_of_proxy (p:=mass d) (x:=point d η) nn full (sq_nonneg η) orig
  have m := (law_proxy_iff (mass d) (point d η) nn ⟨((η^2:ℚ):ℝ),by positivity⟩).mp orig
  have pass := accepts_inner_proxy (p:=mass d) (x:=point d η) (M:=B+h) nn full (sq_nonneg η) (gap_pos ep hp) v m
  unfold candidates
  exact mem_filter.mpr ⟨mem_univ _,full,bounded,pass⟩

end GameUniqueness.EquilibriumCertificates.NoiseTables
