import MatrixGames.EquilibriumCertificates.ScreenedNoiseTables
import MatrixGames.EquilibriumCertificates.RationalMassCodes

/-! # Encoding bounded real atoms by an accepted rational table

The index of a bounded atom is its lattice floor. Two small rational
contractions allow a finite arithmetic screen to certify the original
variance bound. The displacement estimate holds separately for each atom.
-/
namespace GameUniqueness.EquilibriumCertificates.NoiseTables
open MeasureTheory ProbabilityTheory Set Finset Real BoundedNoiseBins RationalNoiseAtoms
open scoped BigOperators NNReal ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem move {e h k B x u : ℝ} (ep : 0<e) (hp : 0<h) (kb : k=e/(e+h))
    (bound : |x|≤B) (near : |u-x|≤h) : |k*(k*u)-x|≤h+2*(h/e)*B := by
  have kp : 0<k := by rw [kb]; positivity
  have ko : k≤1 := by rw [kb,div_le_one (by positivity)]; linarith
  have ks : k^2≤1 := by nlinarith only [mul_le_mul_of_nonneg_left ko kp.le,ko]
  have diff : 1-k=h/(e+h) := by rw [kb]; field_simp
  have dif : 1-k≤h/e := by rw [diff]; exact div_le_div_of_nonneg_left hp.le ep (by linarith)
  have big : 1-k^2≤2*(h/e) := by nlinarith only [sq_nonneg (1-k),dif]
  have tr := abs_add_le (k^2*(u-x)) ((k^2-1)*x)
  rw [show k^2*(u-x)+(k^2-1)*x=k*(k*u)-x by ring] at tr
  simp only [abs_mul,abs_of_nonneg (sq_nonneg k),abs_of_nonpos (sub_nonpos.mpr ks)] at tr
  exact tr.trans (add_le_add ((mul_le_mul ks near (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (by have b := mul_le_mul (show -(k^2-1)≤2*(h/e) by linarith) bound (abs_nonneg _) (by positivity); exact b))

theorem encode [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {J : ℕ} (codes : I→Fin (J+1)) (p : I→ℚ) (given : ∀ i,((codes i:ℕ):ℚ)/J=p i)
    (nn : ∀ i,0≤p i) (full : ∑ i,p i=1) (v : I→ℝ) (mean : ∑ i,(p i:ℝ)*v i=0)
    {B η h : ℚ} (ep : 0<η) (hp : 0<h) (bounded : ∀ i,|v i|≤(B:ℝ))
    (sg : ∀ t : ℝ,(∑ i,(p i:ℝ)*exp (t*v i))≤exp ((η:ℝ)^2*t^2/2)) :
    ∃ d∈candidates I J B η h, mass d=p ∧
      ∀ i,|(output d η i:ℝ)-v i|≤(h:ℝ)+2*((h:ℝ)/(η:ℝ))*(B:ℝ) := by
  let d : Code I J B h := (codes,key v hp bounded)
  have m : mass d=p := funext given
  let z := fun i => ⌊v i/(h:ℝ)⌋
  have pt : point d η=calibrated p η h z := by unfold point; rw [m]; rfl
  obtain ⟨close,good⟩ := location_rounding nn full v mean ep hp sg
  have epos : 0<(η:ℝ) := by exact_mod_cast ep
  have hpos : 0<(h:ℝ) := by exact_mod_cast hp
  have kp : 0<(factor η h:ℝ) := by exact_mod_cast (factor_bounds ep hp).1
  have ko : (factor η h:ℝ)≤1 := by exact_mod_cast (factor_bounds ep hp).2
  have eq (i : I) : (point d η i:ℝ)=(factor η h:ℝ)*(centered p h z i:ℝ) := by rw [pt]; simp [calibrated,factor]
  have pb (i : I) : |point d η i|≤B+h := by
    have near := close i
    change |(centered p h z i:ℝ)-v i|≤_ at near
    have plus := abs_add_le ((centered p h z i:ℝ)-v i) (v i)
    rw [sub_add_cancel] at plus
    have b : |(centered p h z i:ℝ)|≤(B:ℝ)+h := by linarith [bounded i]
    have fin : |(point d η i:ℝ)|≤(B:ℝ)+h := by
      rw [eq,abs_mul,abs_of_nonneg kp.le]
      calc
        _ ≤ 1*|(centered p h z i:ℝ)| := mul_le_mul_of_nonneg_right ko (abs_nonneg _)
        _ ≤ _ := by simpa using b
    exact_mod_cast fin
  refine ⟨d,mem_of_proxy ep hp (by rwa [m]) pb (by rwa [pt,m]),m,?_⟩
  intro i
  have out : (output d η i:ℝ)=(factor η h:ℝ)*((factor η h:ℝ)*(centered p h z i:ℝ)) := by
    dsimp only [output]; rw [Rat.cast_mul,eq]
  rw [out]
  exact move epos hpos (by simp [factor]) (bounded i) (close i)

end
end GameUniqueness.EquilibriumCertificates.NoiseTables
