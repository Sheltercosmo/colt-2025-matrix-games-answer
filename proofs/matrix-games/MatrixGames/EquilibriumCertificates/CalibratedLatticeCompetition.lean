import MatrixGames.EquilibriumCertificates.LatticeLevelCalibration

/-! # One full-lattice experiment gives both original operational comparisons -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory BlockContrast FiniteExperiment FiniteExperiment.Lattice
open scoped NNReal ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {η : ℚ} {ε δ γ : ℝ}

/-- All original payoff matrices and all admissible noise laws obey the stated
multiple of the pointwise optimum at the initial confidence. -/
def relativeCost (P : Rule n m) (c : ℝ≥0) (ε δ v : ℝ) : Prop :=
  ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A c),expected P E≤ENNReal.ofReal (v*(pointwise A c ε δ).toReal)

structure CalibratedLevel (p : LatticeParameters) (ep : 0<η) (ε δ γ : ℝ) : Prop where
  forward : ∀ v : ℝ, 0≤v → ∀ P : Rule n m, globallyCorrect P (sqNN (η:ℝ)) ε δ →
    relativeCost P (sqNN (η:ℝ)) ε δ v → p.budget (n:=n) (m:=m) ep ε δ γ ((1+γ)*v+γ)
  reverse : ∀ v : ℝ, 0≤v → p.budget (n:=n) (m:=m) ep ε δ γ v →
    ∃ P : Rule n m, globallyCorrect P (sqNN (η:ℝ)) ε (δ+4*γ) ∧ relativeCost P (sqNN (η:ℝ)) ε δ ((1+γ)*(v+γ))

/-- For every public tolerance one positive rational noise resolution, one
integer lattice, and one finite horizon suffice simultaneously for every
learner, board, and admissible cell-noise assignment. -/
theorem calibrated_lattice_level (ep : 0<η) (he : 0<ε) (hd : 0≤δ) (hd' : δ<1) (gp : 0<γ)
    (floor : ∀ A : Fin n→Fin m→ℝ, 1-δ≤(pointwise A (sqNN (η:ℝ)) ε δ).toReal) :
    ∃ p : LatticeParameters, CalibratedLevel (n:=n) (m:=m) p ep ε δ γ := by
  obtain ⟨p,⟨f⟩⟩ := exists_fitting_level (n:=n) (m:=m) ep he hd hd' gp
  let o : Cell n m→ℝ := fun _ => 0
  let c := sqNN (η:ℝ)
  let H := p.horizon
  let k := f.repeats
  have Hpos : 0<H := (Nat.zero_le _).trans_lt f.room
  have addCost (A : Fin n→Fin m→ℝ) : ENNReal.ofReal (γ*(1-δ))≤ENNReal.ofReal (γ*(pointwise A c ε δ).toReal) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (floor A) gp.le)
  have oneG : ENNReal.ofReal (1+γ)=1+ENNReal.ofReal γ := by simp [ENNReal.ofReal_add zero_le_one gp.le]
  refine ⟨p,⟨?_,?_⟩⟩
  · intro v vn P correct cost
    apply explicit_lattice_forward P ep p.resolution_pos o p.width_pos p.radius_pos f.radius_lt he hd gp
      f.cutoff k f.repeats_pos f.room (ENNReal.ofReal γ) f.sweep f.fallback correct cost f.forward_risk
    intro A
    let t := (pointwise A c ε δ).toReal
    have tz : 0≤t := ENNReal.toReal_nonneg
    have b := f.forward_cost.trans (addCost A)
    change (1+ENNReal.ofReal γ)*ENNReal.ofReal (v*t)+_≤ENNReal.ofReal (((1+γ)*v+γ)*t)
    refine (add_le_add_left b _).trans_eq ?_
    rw [←oneG,←ENNReal.ofReal_mul (by positivity : 0≤1+γ),←ENNReal.ofReal_add (by positivity) (mul_nonneg gp.le tz)]
    congr 1; change (1+γ)*(v*t)+γ*t=((1+γ)*v+γ)*t;ring
  · intro v vn feasible
    obtain ⟨P,stop,run⟩ := explicit_lattice_learner ep p.resolution_pos o p.width_pos p.radius_pos Hpos he gp
      f.repeats_pos f.sweep feasible
    refine ⟨P,fun A E => ⟨ae_of_all _ (fun w => by obtain ⟨t,ht⟩ := stop w; exact ⟨t,ht.1⟩),?_⟩,?_⟩
    · refine (run A E).1.trans ((add_le_add_right (add_le_add_left f.reverse_risk _) _).trans_eq ?_)
      rw [←ENNReal.ofReal_add (by positivity : 0≤δ+2*γ) gp.le,←ENNReal.ofReal_add (by positivity) gp.le]
      congr 1;ring
    · intro A E
      let t := (pointwise A c ε δ).toReal
      have tz : 0≤t := ENNReal.toReal_nonneg
      have upper := mul_le_mul' (add_le_add_left f.horizon_fee 1) (add_le_add_left (f.reverse_cost.trans (addCost A)) (ENNReal.ofReal (v*t)))
      refine (run A E).2.trans (upper.trans_eq ?_)
      change (1+ENNReal.ofReal γ)*(ENNReal.ofReal (v*t)+ENNReal.ofReal (γ*t))=ENNReal.ofReal ((1+γ)*(v+γ)*t)
      rw [←oneG,←ENNReal.ofReal_add (mul_nonneg vn tz) (mul_nonneg gp.le tz),←ENNReal.ofReal_mul (by positivity : 0≤1+γ)]
      congr 1;ring

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
