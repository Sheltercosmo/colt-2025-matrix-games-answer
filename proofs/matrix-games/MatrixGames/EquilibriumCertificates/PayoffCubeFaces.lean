import MatrixGames.EquilibriumCertificates.IntrinsicCoveringNumber
import MatrixGames.EquilibriumCertificates.UniformSampling

/-! # Finite strategy lists for a cube of payoff matrices

Coordinates of a payoff vector far below the value already satisfy the
minimizer's security inequality. Near the value, the relevant payoff
coordinates together with the strategy coordinates form a bounded subset
of an affine space whose dimension is at most the support size minus one.
-/
namespace GameUniqueness.EquilibriumCertificates.CubeCover
open Set
open scoped BigOperators
noncomputable section
variable {n m : ℕ} {A B : Fin n→Fin m→ℝ} {r e v w : ℝ}

def features (A : Fin n→Fin m→ℝ) (r : ℝ) (U : Finset (Fin n)) (j : Fin m) :
    Fin m ⊕ Fin n → ℝ := Sum.elim (fun k => if k=j then (m:ℝ)*r else 0)
      (fun i => if i∈U then A i j else 0)

def point (A : Fin n→Fin m→ℝ) (r : ℝ) (U : Finset (Fin n)) (q : Fin m→ℝ) :=
  ∑ j, q j • features A r U j

theorem feature_l (q : Fin m→ℝ) (U : Finset (Fin n)) (j : Fin m) :
    point A r U q (.inl j)=q j*((m:ℝ)*r) := by
  unfold point
  simp [Finset.sum_apply,features,mul_ite]

theorem feature_r (q : Fin m→ℝ) (U : Finset (Fin n)) (i : Fin n) :
    point A r U q (.inr i) = if i∈U then rowPay A q i else 0 := by
  unfold point
  by_cases h : i∈U <;> simp [Finset.sum_apply,features,h,rowPay,mul_comm]

def face (A : Fin n→Fin m→ℝ) (r v : ℝ) (S : Finset (Fin m)) (U : Finset (Fin n)) :=
  {q : Fin m→ℝ | IsStrategy q ∧ (∀ j∉S, q j=0) ∧
    (∀ i∈U, v-4*r≤rowPay A q i ∧ rowPay A q i≤v+2*r) ∧ (∀ i∉U, rowPay A q i≤v-4*r)}

private theorem coordinate_le {q : Fin m→ℝ} (h : IsStrategy q) (j) : q j≤1 := by
  rw [←h.2]; exact Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ _)

theorem face_diameter (hr : 0≤r) {S : Finset (Fin m)} {U : Finset (Fin n)} {q t : Fin m→ℝ}
    (hq : q∈face A r v S U) (ht : t∈face A r v S U) :
    dist (point A r U q) (point A r U t) ≤ ((m:ℝ)+6)*r := by
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro (j|i)
  · rw [Real.dist_eq,feature_l,feature_l,←sub_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(m:ℝ)*r)]
    have gap : |q j-t j|≤1 := abs_le.mpr ⟨by linarith [hq.1.1 j,coordinate_le ht.1 j],
      by linarith [ht.1.1 j,coordinate_le hq.1 j]⟩
    nlinarith only [mul_le_mul_of_nonneg_right gap (by positivity : 0≤(m:ℝ)*r),hr]
  · by_cases member : i∈U
    · rw [Real.dist_eq,feature_r,feature_r,if_pos member,if_pos member]
      obtain ⟨l,u⟩ := hq.2.2.1 i member
      obtain ⟨l',u'⟩ := ht.2.2.1 i member
      exact abs_le.mpr ⟨by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hr],
        by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hr]⟩
    · simp only [feature_r,if_neg member,dist_self]; positivity

theorem face_net (hr : 0≤r) (he : 0<e) (S : Finset (Fin m)) (U : Finset (Fin n)) :
    ∃ G : Finset (Fin m→ℝ), (↑G:Set _) ⊆ face A r v S U ∧
      (G.card:ℝ)≤(1+3*(((m:ℝ)+6)*r)/e)^(S.card-1) ∧
      ∀ q∈face A r v S U, ∃ t∈G, dist (point A r U q) (point A r U t) ≤ e := by
  exact IntrinsicCover.simplex_feature_net (features A r U) S _ (by positivity) he
    (fun _ h => ⟨h.1.2,h.2.1⟩) (fun _ h _ h' => face_diameter hr h h')

theorem row_shift {q : Fin m→ℝ} (hq : IsStrategy q) (close : ∀ i j, |B i j-A i j|≤r) (i : Fin n) :
    |rowPay B q i-rowPay A q i|≤r := by
  calc _ = |∑ j, (B i j-A i j)*q j| := by simp [rowPay,sub_mul,Finset.sum_sub_distrib]
       _ ≤ ∑ j, |(B i j-A i j)*q j| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ j, r*q j := Finset.sum_le_sum (fun j _ => by
          rw [abs_mul,abs_of_nonneg (hq.1 j)]; exact mul_le_mul_of_nonneg_right (close i j) (hq.1 j))
       _ = r := by rw [←Finset.mul_sum,hq.2,mul_one]

theorem transfer [NeZero m] (hr : 0<r) (he : 0≤e) (vw : |w-v|≤r)
    (close : ∀ i j, |B i j-A i j|≤r) {U : Finset (Fin n)} {S : Finset (Fin m)}
    {q t : Fin m→ℝ} (hq : ColOptimalAt B w q) (ht : t∈face A r v S U)
    (near : dist (point A r U q) (point A r U t)≤e) (i : Fin n) :
    rowPay B t i ≤ w+2*e := by
  have bounds := (dist_pi_le_iff he).mp near
  by_cases member : i∈U
  · have pay := bounds (.inr i)
    simp only [Real.dist_eq,feature_r,if_pos member] at pay
    have mp : 0<(m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    have error j : |(B i j-A i j)*(t j-q j)|≤e/(m:ℝ) := by
      have coord := bounds (.inl j)
      rw [Real.dist_eq,feature_l,feature_l,←sub_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(m:ℝ)*r)] at coord
      rw [abs_mul,abs_sub_comm (t j) (q j),le_div_iff₀ mp]
      calc _ = ((m:ℝ)*|q j-t j|)*|B i j-A i j| := by ring
           _ ≤ ((m:ℝ)*|q j-t j|)*r := mul_le_mul_of_nonneg_left (close i j) (by positivity)
           _ ≤ e := by nlinarith only [coord]
    have eq : rowPay B t i-rowPay B q i = rowPay A t i-rowPay A q i + ∑ j, (B i j-A i j)*(t j-q j) := by
      unfold rowPay
      simp_rw [mul_sub,sub_mul,Finset.sum_sub_distrib]; ring
    have le := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (le_abs_self _).trans (error j))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ mp.ne'] at le
    linarith [(abs_le.mp pay).1,hq.2 i]
  · have low := ht.2.2.2 i member
    linarith [(abs_le.mp (row_shift ht.1 close i)).2,(abs_le.mp vw).1]

end
end GameUniqueness.EquilibriumCertificates.CubeCover

