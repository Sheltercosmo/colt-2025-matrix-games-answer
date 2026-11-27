import MatrixGames.EquilibriumCertificates.LatentSearchRisk
import MatrixGames.EquilibriumCertificates.DualObservationExperiment
import MatrixGames.EquilibriumCertificates.WorstPointwiseCost

/-! # A dimension-linear statistical lower bound at every success probability -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set LatentSearch
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]

private theorem bounded_half (ν : Measure (Fin 3→ℝ)) [IsProbabilityMeasure ν] :
    ∃ U : ℝ, ENNReal.ofReal (1/2) ≤ ν {z | ∀ j, |z j|≤U} := by
  let D (k : ℕ) := {z : Fin 3→ℝ | ∀ j, |z j|≤(k:ℝ)}
  have mono : Monotone D := fun a b hab z hz j => (hz j).trans (Nat.cast_le.mpr hab)
  have full : (⋃ k, D k)=univ := by
    apply eq_univ_of_forall; intro z
    obtain ⟨k,hk⟩ := exists_nat_gt (∑ i, |z i|)
    exact Set.mem_iUnion.mpr ⟨k,fun j => (Finset.single_le_sum (fun i _ => abs_nonneg (z i)) (Finset.mem_univ j)).trans hk.le⟩
  have lim := tendsto_measure_iUnion_atTop (μ:=ν) mono
  rw [full,measure_univ] at lim
  obtain ⟨k,hk⟩ := (lim.eventually_const_lt (by norm_num : ENNReal.ofReal (1/2:ℝ)<1)).exists
  exact ⟨k,hk.le⟩

private theorem unit_row_price (P : Rule n m) {ε δ T : ℝ} (he : 0<ε) (hd : 0≤δ) (hd' : δ<1)
    (ok : globallyCorrect P 1 ε δ) (ht : 0≤T) (price : ∀ A, expected P (gaussianCells A)≤ENNReal.ofReal T) :
    ((n:ℝ)-1)*(1-δ)/(100000*ε^2) ≤ T := by
  classical
  let R := ((n:ℝ)-1)*(1-δ)
  have nlarge : 2≤n := Fin.nontrivial_iff_two_le.mp inferInstance
  have nr : (2:ℝ)≤n := by exact_mod_cast nlarge
  have rp : 0<R := mul_pos (by linarith) (sub_pos.mpr hd')
  let v : ℝ≥0 := ⟨100000*ε^2/R,by positivity⟩
  have vp : 0<v := show 0<(100000:ℝ)*ε^2/R by positivity
  let ν := Measure.pi fun _ : Fin 3 => gaussianReal 0 v
  obtain ⟨U,half⟩ := bounded_half ν
  let G := 100*(U+100*ε+ε)
  let μ (z : Fin 3→ℝ) := law (gaussianCells (shiftedBoard (reference (n:=n) (m:=m) G) channel z))
  let S (z : Fin 3→ℝ) := stoppedWith P (reportWindow G (100*ε) (12*ε) z)
  let D := {z : Fin 3→ℝ | ∀ j, |z j|≤U}
  have dM : MeasurableSet D := by dsimp [D]; rw [Set.setOf_forall]; exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j).abs measurable_const
  have card : Fintype.card (Ordinary n)=n-1 := by
    change Fintype.card {i : Fin n // ¬ i=0} = _
    rw [Fintype.card_subtype_compl]; simp
  have point (z : Fin 3→ℝ) : D.indicator (fun _ => ENNReal.ofReal R) z ≤ 6*μ z (S z)+ENNReal.ofReal ((100*ε)^2*T) := by
    by_cases mem : z∈D
    · rw [Set.indicator_of_mem mem]
      have b := hidden_search_tradeoff P he hd ok ht price G U z mem le_rfl
      dsimp only at b
      rw [card,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at b
      change R≤6*(μ z).real (S z)+(100*ε)^2*T at b
      have y := ENNReal.ofReal_le_ofReal b
      rw [ENNReal.ofReal_add (by positivity : 0≤6*(μ z).real (S z)) (mul_nonneg (sq_nonneg _) ht),
        ENNReal.ofReal_mul (by norm_num : 0≤(6:ℝ)),ENNReal.ofReal_ofNat,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at y
      exact y
    · simp [Set.indicator_of_not_mem mem]
  have avg := lintegral_mono (μ:=ν) point
  rw [lintegral_indicator dM,lintegral_const,Measure.restrict_apply_univ,lintegral_add_right _ measurable_const,
    lintegral_const,lintegral_const_mul' _ _ (by norm_num : (6:ℝ≥0∞)≠∞),measure_univ,mul_one] at avg
  have win := stopped_posterior_windows P (reference G) channel G (100*ε) (12*ε) v vp (by positivity) ht
    (fun z => price (shiftedBoard _ _ z))
  have joint := (mul_le_mul_left' half (ENNReal.ofReal R)).trans (avg.trans (add_le_add_right (mul_le_mul_left' win 6) _))
  have rb : R*(1/2) ≤ 6*((2*(12*ε))^2*((v:ℝ)⁻¹+T))+(100*ε)^2*T := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_add (by positivity : 0≤6*((2*(12*ε))^2*((v:ℝ)⁻¹+T))) (mul_nonneg (sq_nonneg _) ht),
      ENNReal.ofReal_mul rp.le,ENNReal.ofReal_mul (by norm_num : 0≤(6:ℝ)),ENNReal.ofReal_ofNat]
    exact joint
  have vi : ε^2*(v:ℝ)⁻¹=R/100000 := by change ε^2*(100000*ε^2/R)⁻¹=_; field_simp; ring
  apply (div_le_iff₀ (by positivity : 0<100000*ε^2)).mpr
  change R≤_
  nlinarith only [rb,vi,rp,mul_nonneg ht (sq_nonneg ε)]

theorem unit_minimax_rows {ε δ : ℝ} (he : 0<ε) (hd : 0≤δ) (hd' : δ<1) :
    ENNReal.ofReal (((n:ℝ)-1)*(1-δ)/(100000*ε^2)) ≤ minimax n m 1 ε δ := by
  apply le_iInf; intro Q
  let T := ⨆ (A : Fin n→Fin m→ℝ) (E : CellLaws A 1), expected Q.val E
  by_cases top : T=∞
  · change _≤T; rw [top]; exact le_top
  have price A : expected Q.val (gaussianCells A)≤ENNReal.ofReal T.toReal := by
    rw [ENNReal.ofReal_toReal top]
    exact (le_iSup (fun E : CellLaws A 1 => expected Q.val E) (gaussianCells A)).trans
      (le_iSup (fun B : Fin n→Fin m→ℝ => ⨆ E : CellLaws B 1,expected Q.val E) A)
  change _≤T
  rw [←ENNReal.ofReal_toReal top]
  exact ENNReal.ofReal_le_ofReal (unit_row_price Q.val he hd hd' Q.property ENNReal.toReal_nonneg price)

theorem minimax_transpose (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) :
    minimax m n c ε δ=minimax n m c ε δ := by
  have lower {n m : ℕ} : minimax m n c ε δ≤minimax n m c ε δ := by
    apply le_iInf; intro P
    apply (iInf_le _ ⟨dualRule P.val,dual_correct P.property⟩).trans
    apply iSup_le; intro B; apply iSup_le; intro E
    rw [dual_expected]
    exact (le_iSup (fun F : CellLaws (dual B) c => expected P.val F) (dualCells E)).trans
      (le_iSup (fun A : Fin n→Fin m→ℝ => ⨆ F : CellLaws A c, expected P.val F) (dual B))
  exact le_antisymm lower lower

theorem minimax_scale_le (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) {s : ℝ} (hs : 0<s) :
    minimax n m c ε δ ≤ minimax n m (BlockContrast.sqNN s*c) (s*ε) δ := by
  apply le_iInf; intro Q
  apply (iInf_le _ ⟨scaledRule s Q.val,scaled_correct hs Q.property⟩).trans
  apply iSup_le; intro B; apply iSup_le; intro E
  rw [scaled_expected]
  exact (le_iSup (fun F : CellLaws (scaleBoard s B) _ => expected Q.val F) (scaledCells s E)).trans
    (le_iSup (fun A : Fin n→Fin m→ℝ => ⨆ F : CellLaws A _, expected Q.val F) (scaleBoard s B))

/-- Even arbitrarily small success probabilities require a statistical budget
linear in the number of actions and in that success probability. -/
theorem rare_success_minimax_lower {c : ℝ≥0} {ε δ : ℝ} (hc : 0<c) (he : 0<ε) (hd : 0≤δ) (hd' : δ<1) :
    ENNReal.ofReal (((n:ℝ)+m)*(1-δ)*(c:ℝ)/(400000*ε^2)) ≤ minimax n m c ε δ := by
  let s := sqrt (c:ℝ)
  have sp : 0<s := sqrt_pos.mpr (by exact_mod_cast hc)
  let e := ε/s
  have ep : 0<e := div_pos he sp
  have rows := unit_minimax_rows (n:=n) (m:=m) ep hd hd'
  have cols := unit_minimax_rows (n:=m) (m:=n) ep hd hd'
  rw [minimax_transpose] at cols
  have nn : (2:ℝ)≤n := by exact_mod_cast (Fin.nontrivial_iff_two_le.mp (inferInstance : Nontrivial (Fin n)))
  have mm : (2:ℝ)≤m := by exact_mod_cast (Fin.nontrivial_iff_two_le.mp (inferInstance : Nontrivial (Fin m)))
  have scale : ((n:ℝ)+m)*(1-δ)*(c:ℝ)/(400000*ε^2) = ((n:ℝ)+m)*(1-δ)/(400000*e^2) := by
    dsimp [e,s]; rw [div_pow,sq_sqrt c.coe_nonneg]; field_simp
  rw [scale]
  have suff : ENNReal.ofReal (((n:ℝ)+m)*(1-δ)/(400000*e^2))≤minimax n m 1 e δ := by
    rcases le_total (n:ℝ) (m:ℝ) with h|h
    · apply le_trans (ENNReal.ofReal_le_ofReal ?_) cols
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have b := mul_le_mul_of_nonneg_right (show (n:ℝ)+m≤4*((m:ℝ)-1) by linarith)
        (mul_nonneg (sub_nonneg.mpr hd'.le) (sq_nonneg e))
      nlinarith only [b]
    · apply le_trans (ENNReal.ofReal_le_ofReal ?_) rows
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have b := mul_le_mul_of_nonneg_right (show (n:ℝ)+m≤4*((n:ℝ)-1) by linarith)
        (mul_nonneg (sub_nonneg.mpr hd'.le) (sq_nonneg e))
      nlinarith only [b]
  have sc : BlockContrast.sqNN s*1=c := by ext; simp [s,BlockContrast.sqNN,sq_sqrt c.coe_nonneg]
  have eps : s*e=ε := by dsimp [e]; field_simp
  exact suff.trans (by simpa only [sc,eps] using minimax_scale_le n m 1 e δ sp)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment

