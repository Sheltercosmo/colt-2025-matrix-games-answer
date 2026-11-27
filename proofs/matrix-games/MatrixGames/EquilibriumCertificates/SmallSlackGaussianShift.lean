import MatrixGames.EquilibriumCertificates.PosteriorInvalidation
import MatrixGames.EquilibriumCertificates.UnilateralDesign
import MatrixGames.WeightedCharacteristicFunctions
import MatrixGames.GaussianAuxiliaryDirections

/-! # Gaussian shifts detect small normalized deviation margins -/

open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators ENNReal NNReal

namespace GameUniqueness.EquilibriumCertificates
noncomputable section
variable {I R C : Type*} [Fintype I] [Fintype R] [Fintype C]

private abbrev γ := gaussianReal 0 1

private theorem normal_half : γ.real (Ioi 0) = 1/2 := by
  have hn : γ.real (Iio 0) = γ.real (Ioi 0) := by
    have hp := GaussianBridge.gaussian_neg.measure_preimage (s:=Ioi (0:ℝ)) measurableSet_Ioi.nullMeasurableSet
    have heq : (fun x:ℝ => -x) ⁻¹' Ioi (0:ℝ) = Iio 0 := by ext x; simp
    change γ.real (Iio _) = γ.real (Ioi _)
    simp only [measureReal_def]; rw [← heq, hp]
  haveI : NoAtoms γ := ⟨fun x => gaussianReal_absolutelyContinuous _ (by norm_num) (measure_singleton x)⟩
  have hi : γ.real (Iic (0:ℝ)) = γ.real (Iio 0) := by
    unfold Measure.real
    rw [measure_congr Iio_ae_eq_Iic.symm]
  have hcomp := measureReal_compl (μ:=γ) (s:=Iic (0:ℝ)) measurableSet_Iic
  rw [compl_Iic, measureReal_univ_eq_one, hi, hn] at hcomp
  linarith

/-- A numerical lower bound for the strictly positive Gaussian tail used by
the minimum-slack argument. -/
theorem normal_shift_tail : 99/200 ≤ γ.real (Ioi (1/100 : ℝ)) := by
  let J := Ioc (0:ℝ) (1/100)
  have hi : γ.real J ≤ 1/200 := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ (by norm_num),
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
    have hd (z : ℝ) : gaussianPDFReal 0 1 z ≤ 1/2 := by
      dsimp [gaussianPDFReal]
      norm_num only [NNReal.coe_one, mul_one, sub_zero]
      have hv : 2 ≤ Real.sqrt (2*Real.pi) := by
        apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
        nlinarith [Real.two_le_pi]
      have he : Real.exp (-z^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by
        rw [mul_one, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hv)
    have hJ : volume J ≠ ⊤ := by simp [J]
    have hJ' : volume J < ⊤ := lt_top_iff_ne_top.mpr hJ
    have hg : IntegrableOn (fun _ :ℝ => (1/2:ℝ)) J volume := integrableOn_const.mpr (Or.inr hJ')
    have hf : IntegrableOn (gaussianPDFReal 0 1) J volume := (integrable_gaussianPDFReal 0 1).integrableOn
    have bound := setIntegral_mono_on hf hg (show MeasurableSet J from measurableSet_Ioc) (fun z _ => hd z)
    refine bound.trans ?_
    simp [J, Real.volume_real_Ioc]; norm_num
  have sub : Ioi (0:ℝ) ⊆ J ∪ Ioi (1/100) := by
    intro x hx
    by_cases h : x ≤ 1/100
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr (lt_of_not_ge h)
  have h := (measureReal_mono (μ:=γ) sub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [normal_half] at h
  linarith

theorem gaussian_unit_projection (v : I → ℝ) (hv : ∑ i, (v i)^2 = 1) :
    WeightedChar.projectionLaw γ v = γ := by
  letI : IsFiniteMeasure (WeightedChar.projectionLaw γ v) := by
    unfold WeightedChar.projectionLaw; infer_instance
  apply Measure.ext_of_charFun
  funext t
  rw [WeightedChar.projection_charFun]
  simp_rw [charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
    zero_sub, Complex.ofReal_mul, mul_pow, neg_div]
  have he : ∑ i, ((v i : ℂ))^2 = 1 := by exact_mod_cast hv
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, he, mul_one]

theorem normalized_linear_shift_tail (u : I → ℝ) {a : ℝ} (ha : 0<a) {r : ℝ}
    (margin : r ≤ a/100) (hsize : 1 ≤ ∑ i, (u i)^2) :
    99/200 ≤ (Measure.pi (fun _ : I => γ)).real {z | r < a * ∑ i, u i * z i} := by
  let σ := Real.sqrt (∑ i, (u i)^2)
  have hσ : 1 ≤ σ := by simpa [σ] using Real.sqrt_le_sqrt hsize
  have hσp : 0 < σ := by linarith
  let v i := u i / σ
  have hv : ∑ i, (v i)^2 = 1 := by
    simp only [v, div_pow, ← Finset.sum_div]
    rw [show σ^2 = ∑ i, (u i)^2 by exact Real.sq_sqrt (by positivity), div_self (by linarith)]
  have hm : Measurable (fun x : I → ℝ => ∑ i, v i*x i) := by fun_prop
  have hp : (Measure.pi fun _ : I => γ).real {z | (1:ℝ)/100 < ∑ i, v i*z i} = γ.real (Ioi (1/100)) := by
    conv_rhs => rw [← gaussian_unit_projection v hv, WeightedChar.projectionLaw, measureReal_def,
      Measure.map_apply hm measurableSet_Ioi]
    rfl
  apply (normal_shift_tail.trans_eq hp.symm).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  change 1/100 < ∑ i, v i * z i at hz
  have eq : (∑ i, v i * z i)*σ = ∑ i, u i*z i := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl
    intro i _; dsimp [v]; field_simp
  have h1 := mul_lt_mul_of_pos_right hz hσp
  rw [eq] at h1
  have h2 : (1:ℝ)/100 < ∑ i, u i*z i := by linarith
  exact lt_of_le_of_lt margin (by nlinarith [mul_lt_mul_of_pos_left h2 ha])

/-- Add independent row and column effects sharing one Gaussian scale. -/
def rowColShift (A : R → C → ℝ) (a : ℝ) (z : R ⊕ C → ℝ) (i : R) (j : C) :=
  A i j + a * (z (.inl i) + z (.inr j))

omit [Fintype R] in
private theorem shift_row_pay (A : R → C → ℝ) {q : C → ℝ} (hq : IsStrategy q)
    (a : ℝ) (z : R ⊕ C → ℝ) (i : R) :
    rowPay (rowColShift A a z) q i =
    rowPay A q i + a*(z (.inl i) + ∑ j, q j * z (.inr j)) := by
  unfold rowPay rowColShift
  simp only [add_mul, mul_add, Finset.sum_add_distrib, mul_assoc]
  simp_rw [← Finset.mul_sum, hq.2, mul_one, mul_comm (z (.inr _)) (q _)]

omit [Fintype C] in
private theorem shift_col_pay (A : R → C → ℝ) {p : R → ℝ} (hp : IsStrategy p)
    (a : ℝ) (z : R ⊕ C → ℝ) (j : C) :
    colPay (rowColShift A a z) p j =
    colPay A p j + a*((∑ i, p i * z (.inl i)) + z (.inr j)) := by
  unfold colPay rowColShift
  simp only [mul_add, Finset.sum_add_distrib]
  simp_rw [mul_left_comm (p _) a, ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]

private theorem shift_value (A : R → C → ℝ) {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) (a : ℝ) (z : R ⊕ C → ℝ) :
    baseline (rowColShift A a z) p q =
      baseline A p q + a*((∑ i, p i*z (.inl i)) + ∑ j, q j*z (.inr j)) := by
  unfold baseline
  simp_rw [shift_row_pay A hq, mul_add, Finset.sum_add_distrib, mul_left_comm (p _) a,
    ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]

private theorem modulus_tail {u : I → ℝ} {i : I} {v a r : ℝ} (hv : 0<v) (ha : 0<a)
    (hi : |u i| = v) (hr : r ≤ v*a/100) :
    99/200 ≤ (Measure.pi (fun _ : I => γ)).real {z | r < a * ∑ j, u j * z j} := by
  let f j := u j / v
  have hfi : (f i)^2 = 1 := by
    have := congrArg (fun s : ℝ => s^2) hi
    dsimp only at this
    rw [sq_abs] at this
    simp [f, div_pow, this, hv.ne']
  have hsize : 1 ≤ ∑ j, (f j)^2 :=
    hfi.ge.trans (Finset.single_le_sum (fun j _ => sq_nonneg (f j)) (Finset.mem_univ i))
  apply (normalized_linear_shift_tail f ha (r:=r/v) (by apply (div_le_iff₀ hv).mpr; nlinarith) hsize).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  change r/v < a * ∑ j, f j * z j at hz
  apply (div_lt_iff₀ hv).mp at hz
  change r < _
  convert hz using 1
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro j _; dsimp [f]; field_simp

/-- A row with normalized slack at most a/100 has a fixed probability of
invalidating the chosen answer under the simultaneous row and column prior. -/
theorem small_row_slack_invalidated [DecidableEq R] (A : R → C → ℝ) {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) {i : R} (hi : p i < 1) {ε a : ℝ} (ha : 0<a)
    (hs : rowSlack A ε p q i ≤ (1-p i)*a/100) :
    99/200 ≤ (Measure.pi (fun _ : R ⊕ C => γ)).real {z | ¬ Good (rowColShift A a z) ε p q} := by
  let u : R ⊕ C → ℝ := Sum.elim (fun k => unitWeight i k-p k) (fun _ => 0)
  have harg (z : R ⊕ C → ℝ) : ∑ k, u k*z k = z (.inl i) - ∑ k, p k*z (.inl k) := by
    rw [Fintype.sum_sum_type]
    simp [u, sub_mul, Finset.sum_sub_distrib, unitWeight, ite_mul]
  have ht := modulus_tail (u:=u) (i:=Sum.inl i) (sub_pos.mpr hi) ha
    (by simp [u,unitWeight,abs_of_nonneg (sub_nonneg.mpr hi.le)]) hs
  apply ht.trans (measureReal_mono _ (measure_ne_top _ _))
  intro z hz hg
  change rowSlack A ε p q i < a*∑ k, u k*z k at hz
  rw [harg] at hz
  have h := hg.2.2.1 i
  rw [shift_row_pay A hq, shift_value A hp hq] at h
  unfold rowSlack at hz
  linarith

theorem small_col_slack_invalidated [DecidableEq C] (A : R → C → ℝ) {p : R → ℝ} {q : C → ℝ}
    (hp : IsStrategy p) (hq : IsStrategy q) {j : C} (hj : q j < 1) {ε a : ℝ} (ha : 0<a)
    (hs : colSlack A ε p q j ≤ (1-q j)*a/100) :
    99/200 ≤ (Measure.pi (fun _ : R ⊕ C => γ)).real {z | ¬ Good (rowColShift A a z) ε p q} := by
  let u : R ⊕ C → ℝ := Sum.elim (fun _ => 0) (fun k => q k-unitWeight j k)
  have harg (z : R ⊕ C → ℝ) : ∑ k, u k*z k = (∑ k, q k*z (.inr k)) - z (.inr j) := by
    rw [Fintype.sum_sum_type]
    simp [u, sub_mul, Finset.sum_sub_distrib, unitWeight, ite_mul]
  have ht := modulus_tail (u:=u) (i:=Sum.inr j) (sub_pos.mpr hj) ha
    (by simp [u,unitWeight,abs_of_nonpos (sub_nonpos.mpr hj.le)]) hs
  apply ht.trans (measureReal_mono _ (measure_ne_top _ _))
  intro z hz hg
  change colSlack A ε p q j < a*∑ k, u k*z k at hz
  rw [harg] at hz
  have h := hg.2.2.2 j
  rw [shift_col_pay A hp, shift_value A hp hq] at h
  unfold colSlack at hz
  linarith

end
end GameUniqueness.EquilibriumCertificates
