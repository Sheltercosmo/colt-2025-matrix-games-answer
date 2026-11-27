import MatrixGames.EquilibriumCertificates.SharpAlternativeCover

/-! # Scale equivariance of the continuous-design characteristic -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open _root_.EquilibriumCertificates BlockContrast
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

omit [NeZero n] [NeZero m] in
theorem variance_scaled_strict {A : Fin n → Fin m → ℝ} {ε k : ℝ} (hk : 0<k)
    (x : StrictAnswer A ε) (w : Cell n m → ℝ) (j : Fin n ⊕ Fin m) :
    designVariance w (normalizedDeviation (strictScaleEquiv hk x) j) =
      designVariance w (normalizedDeviation x j)/k^2 := by
  have d (a : Cell n m) : normalizedDeviation (strictScaleEquiv hk x) j a=normalizedDeviation x j a / k := by
    cases j with
    | inl i =>
      change rowScale (strictScaleEquiv hk x) i * rowDeviation x.p x.q i a = rowScale x i * _ / k
      by_cases hi : x.p i<1
      · simp only [rowScale,strictScaleEquiv,Equiv.coe_fn_mk,if_pos hi,rowSlack_scale]; ring
      · simp only [rowScale,strictScaleEquiv,Equiv.coe_fn_mk,if_neg hi,zero_mul,zero_div]
    | inr i =>
      change colScale (strictScaleEquiv hk x) i * colDeviation x.p x.q i a = colScale x i * _ / k
      by_cases hi : x.q i<1
      · simp only [colScale,strictScaleEquiv,Equiv.coe_fn_mk,if_pos hi,colSlack_scale]; ring
      · simp only [colScale,strictScaleEquiv,Equiv.coe_fn_mk,if_neg hi,zero_mul,zero_div]
  unfold designVariance
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [d,div_pow]
  ring

private theorem lowerBounded {I J : Type*} [Fintype I] [Nonempty J] (u : J → I → ℝ) :
    BddBelow (achievableBounds u) := by
  refine ⟨0,?_⟩
  rintro s ⟨w,hw,_,q⟩
  exact (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le).trans
    (q (Classical.choice ‹Nonempty J›))

private theorem inhabitedBounds {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] (u : J → I → ℝ) :
    (achievableBounds u).Nonempty := by
  obtain ⟨w,hw,sum,bnd⟩ := exists_positive_design u zero_lt_one
  exact ⟨_,w,hw,sum,bnd⟩

theorem designTime_scale {A : Fin n → Fin m → ℝ} {ε k : ℝ} (hk : 0<k) (η : ℝ) (x : StrictAnswer A ε) :
    fixedDesignTime (k*η) (strictScaleEquiv hk x)=fixedDesignTime η x := by
  let U := achievableBounds (normalizedDeviation x)
  let V := achievableBounds (normalizedDeviation (strictScaleEquiv hk x))
  have k2 := sq_pos_of_pos hk
  have a : sInf V*k^2 ≤ sInf U := by
    apply le_csInf (inhabitedBounds _) _
    rintro s ⟨w,hw,sum,bd⟩
    apply (le_div_iff₀ k2).mp
    apply csInf_le (lowerBounded _)
    exact ⟨w,hw,sum,fun j => (variance_scaled_strict hk x w j).trans_le
      (div_le_div_of_nonneg_right (bd j) k2.le)⟩
  have b : sInf U/k^2 ≤ sInf V := by
    apply le_csInf (inhabitedBounds _) _
    rintro s ⟨w,hw,sum,bd⟩
    apply (div_le_iff₀ k2).mpr
    apply csInf_le (lowerBounded _)
    refine ⟨w,hw,sum,?_⟩
    intro j
    exact (div_le_iff₀ k2).mp ((variance_scaled_strict hk x w j).symm.trans_le (bd j))
  have eq := le_antisymm a ((div_le_iff₀ k2).mp b)
  apply congrArg ENNReal.ofReal
  change 2*(k*η)^2*sInf V = 2*η^2*sInf U
  rw [←eq]; ring

theorem characteristic_scale {A : Fin n → Fin m → ℝ} {ε k : ℝ} (hk : 0<k) (η : ℝ) :
    designCharacteristic (scaleBoard k A) (k*ε) (k*η)=designCharacteristic A ε η := by
  let e := strictScaleEquiv (A:=A) (ε:=ε) hk
  apply le_antisymm
  · apply le_iInf
    intro x
    exact (iInf_le _ (e x)).trans_eq (designTime_scale hk η x)
  · apply le_iInf
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (iInf_le _ x).trans_eq (designTime_scale hk η x).symm

theorem characteristic_normalize (A : Fin n → Fin m → ℝ) {c : ℝ≥0} (hc : 0<c) (ε : ℝ) :
    designCharacteristic (normalizedBoard A c) (ε/Real.sqrt c) 1=designCharacteristic A ε (Real.sqrt c) := by
  have p : 0<Real.sqrt c := Real.sqrt_pos.mpr (by exact_mod_cast hc)
  have b : scaleBoard (Real.sqrt c) (normalizedBoard A c)=A := by ext; dsimp [scaleBoard,normalizedBoard]; field_simp
  have he : Real.sqrt c * (ε/Real.sqrt c)=ε := by field_simp
  simpa only [b,he,mul_one] using
    (characteristic_scale (A:=normalizedBoard A c) (ε:=ε/Real.sqrt c) p 1).symm

theorem characteristic_ne_top (A : Fin n → Fin m → ℝ) {ε : ℝ} (he : 0<ε) (η : ℝ) :
    designCharacteristic A ε η ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ (selectedStrict A he) : designCharacteristic A ε η≤_)

theorem characteristic_pos [Nontrivial (Fin n)] (A : Fin n → Fin m → ℝ) {ε η : ℝ} (he : 0<ε) (hη : 0<η) :
    0<designCharacteristic A ε η := by
  have rp : 0<CommonAnswer.radius A ε := (half_pos he).trans_le (CommonAnswer.saddle_le_radius A he)
  have hp : 0<ENNReal.ofReal (η^2/(4*(CommonAnswer.radius A ε)^2)) := ENNReal.ofReal_pos.mpr (by positivity)
  apply lt_of_lt_of_le hp (le_iInf fun x => (CommonAnswer.radius_precision A he x η).trans
    (precision_le_fixedDesignTime η x))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
