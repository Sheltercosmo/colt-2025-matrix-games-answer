import MatrixGames.EquilibriumCertificates.AdaptiveContrastBlocks
import MatrixGames.EquilibriumCertificates.BoundedHorizonApproximation

/-! # Simultaneous validation by a fresh uniform sweep

A single sweep estimates any finite family of payoff contrasts chosen from
the preceding observations. Its precision is governed by the squared norm
of each contrast. The observations can be shared by all the estimates.
-/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Holdout
open MeasureTheory ProbabilityTheory Real Set Finset BlockContrast
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ}

def cellAt (k : ℕ) (i : Fin (sweepLength n m k)) : Cell n m :=
  ((Fintype.equivFin (Cell n m × Fin k)).symm i).1

def batch (k : ℕ) (g : Past → Cell n m → ℝ) (mg : Measurable g) :
    LinearBatch n m (sweepLength n m k) where
  cell _ := cellAt k
  weight h i := g h (cellAt k i)/k
  cell_m := measurable_const
  weight_m := measurable_pi_lambda _ fun _ => mg.eval.div_const _

theorem score {k : ℕ} (hk : 0<k) (g : Past → Cell n m → ℝ) (mg : Measurable g)
    (A : Fin n→Fin m→ℝ) (h : Past) :
    (batch k g mg).score A h = ∑ a, g h a * A a.1 a.2 := by
  unfold LinearBatch.score
  rw [←Equiv.sum_comp (Fintype.equivFin (Cell n m × Fin k))]
  simp only [batch,cellAt,Equiv.symm_apply_apply,Fintype.sum_prod_type,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact sum_congr rfl fun a _ => by field_simp

theorem variance {k : ℕ} (hk : 0<k) (g : Past → Cell n m → ℝ) (mg : Measurable g)
    (h : Past) (c : ℝ≥0) :
    (∑ i, (sqNN ((batch k g mg).weight h i)*c:ℝ≥0) : ℝ≥0) =
      (∑ a, sqNN (g h a))*c/k := by
  apply NNReal.eq
  push_cast
  rw [←Equiv.sum_comp (Fintype.equivFin (Cell n m × Fin k))]
  simp only [batch,cellAt,Equiv.symm_apply_apply,Fintype.sum_prod_type,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,sqNN]
  rw [Finset.sum_mul, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Finset.sum_div]
  apply sum_congr rfl
  intro j _
  field_simp
  ring

theorem family_tail {J : Type*} [Fintype J] (P : Rule n m) (H : ℕ) {k : ℕ} (hk : 0<k)
    (runs : ∀ i : Fin (sweepLength n m k), ∀ h, P.cell (H+i.val) h = cellAt k i)
    {A : Fin n→Fin m→ℝ} {c v : ℝ≥0} (E : CellLaws A c) (vp : 0<v)
    (g : J → Past → Cell n m → ℝ) (mg : ∀ j, Measurable (g j))
    (bound : ∀ j h, (∑ a, sqNN (g j h a))*c/k ≤ v)
    {d : ℝ} (hd : 0<d) :
    law E {ω | ∃ j, d < |(batch k (g j) (mg j)).readout H (atStage P ω (H+sweepLength n m k)) -
      ∑ a, g j (atStage P ω H) a * A a.1 a.2|} ≤
      Fintype.card J * ENNReal.ofReal (2*exp (-d^2/(2*v))) := by
  simp only [Set.setOf_exists]
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _j : J, ENNReal.ofReal (2*exp (-d^2/(2*v))) := by
      apply sum_le_sum
      intro j _
      have risk := operational_batch_tail P (batch k (g j) (mg j)) E H runs vp
        (fun h => (variance hk _ _ h _).le.trans (bound j h)) hd Set.univ MeasurableSet.univ
      simpa only [score hk,Set.mem_univ,true_and,Set.preimage_univ,measure_univ,one_mul] using risk
    _ = _ := by simp [nsmul_eq_mul]

/-- All pairwise row and column payoff differences determine the duality gap. -/
def gapWeights (x : Answer n m) (i : Fin n) (j : Fin m) (a : Cell n m) : ℝ :=
  (if a.1=i then x.2 a.2 else 0) - (if a.2=j then x.1 a.1 else 0)

theorem gap_score (x : Answer n m) (i : Fin n) (j : Fin m) (A : Fin n→Fin m→ℝ) :
    ∑ a, gapWeights x i j a * A a.1 a.2 = rowPay A x.2 i-colPay A x.1 j := by
  simp only [gapWeights,sub_mul,sum_sub_distrib,Fintype.sum_prod_type,ite_mul,zero_mul]
  simp [rowPay,colPay,Finset.sum_ite,Finset.sum_comm,mul_comm]

theorem gap_norm (x : Answer n m) (i : Fin n) (j : Fin m) :
    ∑ a,(gapWeights x i j a)^2 ≤ 2*((∑ l,(x.1 l)^2)+(∑ l,(x.2 l)^2)) := by
  let u := fun a : Cell n m => if a.1=i then x.2 a.2 else 0
  let v := fun a : Cell n m => if a.2=j then x.1 a.1 else 0
  calc
    _ ≤ ∑ a : Cell n m,2*((u a)^2+(v a)^2) := sum_le_sum fun a _ => by
      change (u a-v a)^2 ≤ _
      nlinarith [sq_nonneg (u a+v a)]
    _ = _ := by
      rw [←mul_sum,sum_add_distrib]
      change (2:ℝ) * ((∑ a : Fin n × Fin m,(if a.1=i then x.2 a.2 else 0)^2) +
        ∑ a : Fin n × Fin m,(if a.2=j then x.1 a.1 else 0)^2) = _
      simp only [Fintype.sum_prod_type,ite_pow,zero_pow (by decide : 2≠0)]
      simp [Finset.sum_ite,Finset.sum_comm,add_comm]

theorem good_of_gap {A : Fin n→Fin m→ℝ} {ε : ℝ} {x : Answer n m}
    (hp : IsStrategy x.1) (hq : IsStrategy x.2)
    (gap : ∀ i j,rowPay A x.2 i-colPay A x.1 j≤ε) : Good A ε x.1 x.2 := by
  have identity : ∑ j, x.2 j*colPay A x.1 j=baseline A x.1 x.2 := by
    unfold baseline rowPay colPay
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  refine ⟨hp,hq,?_,?_⟩
  · intro i
    have hh := sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (gap i j) (hq.1 j))
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hq.2,one_mul,identity] at hh
    exact hh
  · intro j
    have hh := sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (gap i j) (hp.1 i))
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hp.2,one_mul] at hh
    exact hh

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Holdout
