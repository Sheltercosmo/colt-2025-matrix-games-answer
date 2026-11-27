import MatrixGames.EquilibriumCertificates.CalibratedLatticeCompetition
import MatrixGames.EquilibriumCertificates.CompetitiveCostCalibration

/-! # Comparing a finite-prior Bellman value with the unrestricted competitive price -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open BlockContrast FiniteExperiment FiniteExperiment.Lattice
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
variable {η : ℚ} {ε δ γ : ℝ}

def LatticeParameters.priorValue (p : LatticeParameters) (ep : 0<η) (ε δ γ : ℝ) : ℝ≥0∞ :=
  let E := fun i => (p.game (n:=n) (m:=m) ep i).experiment ε
  let t := fun i => (pointwise i.1 (sqNN (η:ℝ)) ε δ).toReal
  ⨆ w : Prices E, ENNReal.ofReal (priceValue E t p.horizon (δ+2*γ) w)

theorem prior_value_eq_infimum (p : LatticeParameters) (ep : 0<η) (he : 0<ε)
    (hd : 0<δ) (h1 : δ<1) (gp : 0<γ) :
    p.priorValue (n:=n) (m:=m) ep ε δ γ =
      sInf {z | ∃ v : ℝ, 0≤v ∧ p.budget (n:=n) (m:=m) ep ε δ γ v ∧ z=ENNReal.ofReal v} := by
  have pos : 0<sqNN (η:ℝ) := sq_pos_of_pos (show 0<(η:ℝ) by exact_mod_cast ep)
  exact (matrix_game_lattice_value (p.game ep) p.horizon pos he hd h1 (show 0<δ+2*γ by positivity)).symm

theorem prior_value_bounds (p : LatticeParameters) (ep : 0<η) (he : 0<ε)
    (hd : 0<δ) (h1 : δ<1) (gp : 0<γ) (cal : CalibratedLevel (n:=n) (m:=m) p ep ε δ γ)
    {Q : Rule n m} {U : ℝ} (un : 0≤U) (backup : globallyCorrect Q (sqNN (η:ℝ)) ε (δ/2))
    (backupCost : ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A (sqNN (η:ℝ))), expected Q E≤ENNReal.ofReal U) :
    let R := (competitive n m (sqNN (η:ℝ)) ε δ).toReal
    let V := p.priorValue (n:=n) (m:=m) ep ε δ γ
    V≠⊤ ∧ V.toReal≤(1+γ)*(R+γ)+γ ∧
      (R-8*γ/δ*U/(1-δ))/(1+γ)-2*γ ≤ V.toReal := by
  let c := sqNN (η:ℝ)
  let R := competitive n m c ε δ
  let V := p.priorValue (n:=n) (m:=m) ep ε δ γ
  have cp : 0<c := sq_pos_of_pos (show 0<(η:ℝ) by exact_mod_cast ep)
  have rfin : R≠⊤ := competitive_finite cp he hd h1
  have pos : 0<R.toReal+γ := by positivity
  have nf := fun A : Fin n→Fin m→ℝ => pointwise_ne_top_of_confidence A cp he hd h1.le
  have floor := fun A : Fin n→Fin m→ℝ => uniform_pointwise_floor A cp he hd h1
  have nz (A : Fin n→Fin m→ℝ) : pointwise A c ε δ≠0 := by
    intro z
    have f := floor A
    rw [z,ENNReal.toReal_zero] at f
    linarith
  have near : R<ENNReal.ofReal (R.toReal+γ) := by
    conv_lhs => rw [←ENNReal.ofReal_toReal rfin]
    exact (ENNReal.ofReal_lt_ofReal_iff pos).mpr (lt_add_of_pos_right _ gp)
  obtain ⟨P,ok,cost⟩ := near_optimal_common_rule pos nf nz near
  have good := cal.forward _ pos.le P ok cost
  have up : V≤ENNReal.ofReal ((1+γ)*(R.toReal+γ)+γ) := by
    rw [show V=p.priorValue (n:=n) (m:=m) ep ε δ γ from rfl,prior_value_eq_infimum p ep he hd h1 gp]
    exact sInf_le ⟨_,by positivity,good,rfl⟩
  have vf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top up
  refine ⟨vf,?_,?_⟩
  · simpa only [ENNReal.toReal_ofReal (by positivity : 0≤(1+γ)*(R.toReal+γ)+γ)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top up
  · have posV : 0<V.toReal+γ := by positivity
    have almost : V<ENNReal.ofReal (V.toReal+γ) := by
      conv_lhs => rw [←ENNReal.ofReal_toReal vf]
      exact (ENNReal.ofReal_lt_ofReal_iff posV).mpr (lt_add_of_pos_right _ gp)
    change p.priorValue (n:=n) (m:=m) ep ε δ γ < _ at almost
    rw [prior_value_eq_infimum p ep he hd h1 gp,sInf_lt_iff] at almost
    obtain ⟨_,⟨v,vn,budget,rfl⟩,close⟩ := almost
    have vl := ((ENNReal.ofReal_lt_ofReal_iff posV).mp close).le
    obtain ⟨P,safe,price⟩ := cal.reverse v vn budget
    have bound := restore_common_confidence hd (by positivity : 0<4*γ)
      (by positivity : 0≤(1+γ)*(v+γ)) un (sub_pos.mpr h1) safe backup price backupCost floor
    have valid := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
    have den := sub_pos.mpr h1
    rw [ENNReal.toReal_ofReal (by positivity)] at valid
    change (R.toReal-8*γ/δ*U/(1-δ))/(1+γ)-2*γ ≤ V.toReal
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ (by positivity : 0<1+γ)).mpr
    have grow := mul_le_mul_of_nonneg_left (add_le_add_right vl γ) (by positivity : 0≤1+γ)
    change R.toReal≤_ at valid
    have fee : 2*(4*γ)/δ*U/(1-δ)=8*γ/δ*U/(1-δ) := by ring
    rw [fee] at valid
    have seq := valid.trans (add_le_add_right grow _)
    calc
      R.toReal - 8*γ/δ*U/(1-δ) ≤ (1+γ)*(V.toReal+γ+γ) := sub_le_iff_le_add.mpr seq
      _ = (V.toReal+2*γ)*(1+γ) := by ring

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
