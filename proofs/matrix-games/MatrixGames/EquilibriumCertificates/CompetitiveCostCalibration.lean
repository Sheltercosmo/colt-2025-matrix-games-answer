import MatrixGames.EquilibriumCertificates.CompetitiveConfidenceRestoration

/-! # Uniform positive and finite normalizations for the competitive ratio -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]
variable {c : ℝ≥0} {ε δ : ℝ}

theorem uniform_pointwise_floor (A : Fin n→Fin m→ℝ) (hc : 0<c) (he : 0<ε)
    (hd : 0<δ) (h1 : δ<1) : 1-δ≤(pointwise A c ε δ).toReal := by
  have n2 := Fin.nontrivial_iff_two_le.mp (inferInstance : Nontrivial (Fin n))
  have fn : (1:ℝ≥0∞)≤↑(n/2:ℕ) := by exact_mod_cast (show 1≤n/2 by omega)
  have bound := (mul_le_mul_right' (fn.trans (le_max_left (↑(n/2:ℕ):ℝ≥0∞) ↑(m/2:ℕ))) (1-ENNReal.ofReal δ)).trans (pointwise_ge_paired_action_coverage A c ε δ)
  rw [one_mul,←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ hd.le] at bound
  simpa only [ENNReal.toReal_ofReal (sub_nonneg.mpr h1.le)] using
    ENNReal.toReal_mono (pointwise_ne_top_of_confidence A hc he hd h1.le) bound

omit [Nontrivial (Fin n)] [Nontrivial (Fin m)] in
theorem fixed_cost_backup (hc : 0<c) (he : 0<ε) (hd : 0<δ) :
    ∃ (Q : Rule n m) (U : ℝ), 0≤U ∧ globallyCorrect Q c ε (δ/2) ∧
      ∀ (A : Fin n→Fin m→ℝ) (E : CellLaws A c), expected Q E≤ENNReal.ofReal U := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8*(c:ℝ)*Real.log (2*n*m/(δ/2))/ε^2)
  have budget : 8*(c:ℝ)*Real.log (2*n*m/(δ/2))≤((k+1:ℕ):ℝ)*ε^2 :=
    (div_le_iff₀ (sq_pos_of_pos he)).mp (hk.le.trans (by push_cast; linarith))
  refine ⟨sweep (k+1),↑(n*m*(k+1):ℕ),Nat.cast_nonneg _,sweep_global (Nat.succ_pos _) he (by positivity) hc budget,fun A E => ?_⟩
  rw [sweep_expected,ENNReal.ofReal_natCast]

theorem competitive_finite (hc : 0<c) (he : 0<ε) (hd : 0<δ) (h1 : δ<1) :
    competitive n m c ε δ≠⊤ := by
  obtain ⟨Q,U,un,ok,cost⟩ := fixed_cost_backup (n:=n) (m:=m) hc he hd
  have qp : globallyCorrect Q c ε δ := by
    intro A E
    exact ⟨(ok A E).1,(ok A E).2.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  apply (competitive_le qp).trans
  apply ratio_from_expected _ (div_nonneg un (sub_nonneg.mpr h1.le))
  intro A E
  refine (cost A E).trans (ENNReal.ofReal_le_ofReal ?_)
  have floor := uniform_pointwise_floor A hc he hd h1
  calc
    U = U/(1-δ)*(1-δ) := (div_mul_cancel₀ _ (sub_pos.mpr h1).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left floor (div_nonneg un (sub_nonneg.mpr h1.le))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
