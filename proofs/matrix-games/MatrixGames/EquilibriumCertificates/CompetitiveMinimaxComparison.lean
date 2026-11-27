import MatrixGames.EquilibriumCertificates.CompetitiveCost
import MatrixGames.EquilibriumCertificates.GatedSampling

/-! # Comparing the operational minimax and competitive criteria -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open scoped ENNReal NNReal
noncomputable section
variable {n m : ℕ} {c : ℝ≥0} {ε δ : ℝ}

theorem minimax_le_pointwise_ceiling_mul_competitive {U : ℝ} (up : 0<U)
    (floorPos : ∀ A : Fin n→Fin m→ℝ, 0<pointwise A c ε δ)
    (ceiling : ∀ A : Fin n→Fin m→ℝ, pointwise A c ε δ ≤ ENNReal.ofReal U) :
    minimax n m c ε δ ≤ ENNReal.ofReal U*competitive n m c ε δ := by
  unfold competitive
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr up).ne' ENNReal.ofReal_ne_top]
  apply le_iInf; intro P
  apply (iInf_le _ P).trans
  apply iSup_le; intro A
  have f := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ceiling A)
  have le := (ENNReal.div_le_iff (floorPos A).ne' f).mp (named_ratio_le P.val A c ε δ)
  calc _ ≤ ruleRatio P.val c ε δ * pointwise A c ε δ := le
       _ ≤ ruleRatio P.val c ε δ * ENNReal.ofReal U := mul_le_mul_left' (ceiling A) _
       _ = _ := mul_comm ..

theorem pointwise_floor_mul_competitive_le_minimax {ℓ : ℝ} (hp : 0<ℓ)
    (floorBound : ∀ A : Fin n→Fin m→ℝ, ENNReal.ofReal ℓ ≤ pointwise A c ε δ)
    (finite : ∀ A : Fin n→Fin m→ℝ, pointwise A c ε δ≠⊤) :
    ENNReal.ofReal ℓ*competitive n m c ε δ ≤ minimax n m c ε δ := by
  apply le_iInf; intro P
  apply (mul_le_mul_left' (competitive_le P.2) _).trans
  unfold ruleRatio
  rw [ENNReal.mul_iSup]
  apply iSup_le; intro A
  let S := ⨆ E : CellLaws A c, expected P.val E
  calc _ ≤ pointwise A c ε δ*(S/pointwise A c ε δ) := mul_le_mul_right' (floorBound A) _
       _ = S := by
            rw [mul_comm]; exact ENNReal.div_mul_cancel ((ENNReal.ofReal_pos.mpr hp).trans_le (floorBound A)).ne' (finite A)
       _ ≤ _ := le_iSup (fun B : Fin n→Fin m→ℝ => ⨆ E : CellLaws B c, expected P.val E) A

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
