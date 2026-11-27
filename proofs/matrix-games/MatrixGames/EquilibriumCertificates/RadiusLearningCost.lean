import MatrixGames.EquilibriumCertificates.CommonAnswerRadius

/-! # Pointwise learning at fixed dimension from the common-answer radius

The strategy pair attaining the largest entrywise perturbation radius has
small precision cost simultaneously for every row and column. This supplies
the upper bound complementary to the operational radius lower bound. -/

namespace GameUniqueness.EquilibriumCertificates.CommonAnswer
open Real AdaptiveExperiment
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ}

private theorem side_radius_cost {I : Type*} [Fintype I] {w s : I → ℝ}
    {r : ℝ} (hr : 0<r) (safe : ∀ i, r*(2*(1-w i)) ≤ s i) :
    (∑ i, if w i<1 then (1-w i)^2/(s i)^2 else 0) ≤
      (Fintype.card I:ℝ)/(4*r^2) := by
  calc
    _ ≤ ∑ _i : I, (1:ℝ)/(4*r^2) := Finset.sum_le_sum (fun i _ => by
      split_ifs with h
      · have hp := mul_pos hr (show 0<2*(1-w i) by linarith)
        have sq := pow_le_pow_left₀ hp.le (safe i) 2
        apply (div_le_div_iff₀ (sq_pos_of_pos (hp.trans_le (safe i))) (by positivity)).mpr
        nlinarith [sq]
      · positivity)
    _ = _ := by simp; ring

theorem attained_radius_certificate [Nontrivial (Fin n)] [NeZero n] [NeZero m]
    (A : Fin n → Fin m → ℝ) {ε : ℝ} (he : 0<ε) (η : ℝ) :
    ∃ x : StrictAnswer A ε, footprint x ≤ n*m ∧
      precision η x ≤ ENNReal.ofReal (η^2*((n:ℝ)+m)/(4*(radius A ε)^2)) := by
  let r := radius A ε
  have hr : 0<r := (show (0:ℝ)<ε/2 by positivity).trans_le (saddle_le_radius A he)
  obtain ⟨_,z,hz⟩ := radius_attained A he
  obtain ⟨hp,hq,hrow,hcol⟩ := (protects_iff A ε hr.le z).mp hz
  let x : StrictAnswer A ε := ⟨z.1,z.2,hp,hq,fun i hi =>
    (mul_pos hr (show 0<2*(1-z.1 i) by linarith)).trans_le (hrow i),fun j hj =>
    (mul_pos hr (show 0<2*(1-z.2 j) by linarith)).trans_le (hcol j)⟩
  refine ⟨x,?_,?_⟩
  · have bp : (support x.p).card ≤ n := by simpa using Finset.card_le_univ (support x.p)
    have bq : (support x.q).card ≤ m := by simpa using Finset.card_le_univ (support x.q)
    unfold footprint
    rw [Fintype.card_fin,Fintype.card_fin]
    apply (cellCount_mono (n:=n) (m:=m) bp bq le_rfl le_rfl).trans_eq
    simp only [cellCount,Nat.sub_self,Nat.zero_mul,Nat.add_zero,Nat.mul_comm m n]
  · have rs := side_radius_cost hr hrow
    have cs := side_radius_cost hr hcol
    simp only [Fintype.card_fin] at rs cs
    apply ENNReal.ofReal_le_ofReal
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add rs cs) (sq_nonneg η))
    dsimp only [r]
    ring_nf <;> rfl

theorem pointwise_radius_upper [Nontrivial (Fin n)] [NeZero n] [NeZero m]
    (A : Fin n → Fin m → ℝ) {c : ℝ≥0} (hc : 0<c) {ε δ : ℝ}
    (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    pointwise A c ε δ ≤ 27648*((n*m:ℕ) + ENNReal.ofReal (log (1/δ))*
      ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/(4*(radius A ε)^2))) := by
  obtain ⟨x,k,h⟩ := attained_radius_certificate A he (sqrt c)
  rw [sq_sqrt (show 0≤(c:ℝ) from c.2)] at h
  refine (pointwise_envelope_upper A hc he hd small).trans (mul_le_mul_left' ?_ _)
  refine (iInf_le _ x).trans (add_le_add ?_ (mul_le_mul_left' h _))
  exact_mod_cast k

end
end GameUniqueness.EquilibriumCertificates.CommonAnswer
