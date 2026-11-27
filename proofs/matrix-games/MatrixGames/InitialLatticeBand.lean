import MatrixGames.SymmetricLatticeBounds
import MatrixGames.ValueDistributionFromShape

/-! Initial nonresonance follows from a normalized direction's first moment. -/
namespace GameUniqueness.InitialLatticeBand
open MeasureTheory Real ProbabilityTheory ValueFromShape FairLatticeAnticoncentration
open scoped BigOperators

private theorem round_cost (x : ℝ) : |x|-4*x^2 ≤ |x-(round x:ℝ)| := by
  by_cases h : |x|<1/2
  · have z : round x=0 := round_eq_zero_iff.mpr ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩
    simpa only [z,Int.cast_zero,sub_zero] using sub_le_self |x| (by positivity : 0≤4*x^2)
  · have hu := le_of_not_gt h
    have v := mul_le_mul_of_nonneg_right hu (abs_nonneg x)
    nlinarith only [v,sq_abs x,abs_nonneg (x-(round x:ℝ)),sq_nonneg x]

theorem of_mass {N : ℕ} (hn : 0<N) (u : Fin N → ℝ) (nonneg : ∀ j, 0≤u j)
    (unit : ∑ j, (u j)^2=1) (a : ℝ) (ha : 0<a) (mass : a*sqrt N≤∑ j,u j) (α : ℝ) :
    avoids u (a/2) α (a/8*sqrt N) := by
  intro θ hθ
  let d := fun j => θ*u j-(round (θ*u j):ℝ)
  have h j := round_cost (θ*u j)
  simp only [abs_mul,abs_of_nonneg (nonneg _),mul_pow] at h
  have sub := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
  simp only [Finset.sum_sub_distrib,← mul_assoc,← Finset.mul_sum,unit,mul_one] at sub
  have cmp := mul_le_mul_of_nonneg_left mass (abs_nonneg θ)
  have small := mul_le_mul_of_nonneg_right hθ (abs_nonneg θ)
  have gain : |θ| * (a/2)*sqrt N ≤ ∑ j, |d j| := by
    change _ ≤ ∑ j, |θ*u j-(round (θ*u j):ℝ)| 
    nlinarith only [sub,cmp,small,sq_abs θ]
  have upper := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin N => (1:ℝ)) (fun j => |d j|)
  simp only [one_mul,one_pow,sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at upper
  have sn : 0<sqrt N := sqrt_pos.mpr (by exact_mod_cast hn)
  have root : |θ| * (a/2) ≤ sqrt (∑ j, d j^2) := by
    apply le_of_mul_le_mul_right (a:=sqrt N) _ sn
    simpa only [mul_comm (sqrt (N:ℝ))] using gain.trans upper
  have power := pow_le_pow_left₀ (mul_nonneg (abs_nonneg θ) (half_pos ha).le) root 2
  rw [mul_pow,sq_abs,sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (d j))] at power
  apply (min_le_left _ _).trans
  simpa only [mul_pow,mul_comm] using power

theorem of_shape {N : ℕ} (hn : 0<N) (w : Fin N → ℝ) (nneg : ∀ j, 0≤w j)
    (close : Close w (1/(2*sqrt π))) :
    ∃ u : Fin N → ℝ, (∀ j,0≤u j) ∧ ∑ j, (u j)^2=1 ∧
      0<∑ j,u j ∧ w=(fun j => u j/(∑ i, u i)) ∧
      ∀ α : ℝ, avoids u ((1/(2*sqrt π))/2) α ((1/(2*sqrt π))/8*sqrt N) := by
  obtain ⟨u,P,unit,mass,rfl,idx,gauss,cost⟩ := close
  have nn (j) : 0 ≤ u j := by
    have h := mul_nonneg (nneg j) mass.le
    simpa only [div_mul_cancel₀ _ mass.ne'] using h
  have s : 0<sqrt N := sqrt_pos.mpr (by exact_mod_cast hn)
  have c := (abs_le.mp ((StrategyThreshold.mean_error (fun i => sqrt N*u i) P idx gauss).trans cost)).1
  rw [←Finset.mul_sum] at c
  have denom : 0<(N:ℝ) := by exact_mod_cast hn
  have m : (1/(2*sqrt π))≤(sqrt N*∑ j, u j)/(N:ℝ) := by
    have eqn : (1:ℝ)/sqrt π=2*(1/(2*sqrt π)) := by ring
    linarith only [c,eqn]
  refine ⟨u,nn,unit,mass,rfl,fun α => of_mass hn u nn unit _ (by positivity) ?_ α⟩
  apply le_of_mul_le_mul_right (a:=sqrt N) _ s
  have H := (le_div_iff₀ denom).mp m
  calc
    _ = 1/(2*sqrt π)*(N:ℝ) := by rw [mul_assoc,←sq,sq_sqrt denom.le]
    _ ≤ _ := H.trans_eq (mul_comm ..)

end GameUniqueness.InitialLatticeBand
