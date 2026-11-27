import MatrixGames.EquilibriumCertificates.LocalProfileLearner
import MatrixGames.EquilibriumCertificates.PointwiseConfidenceContinuity

/-! # Confidence repair and normalization for the local-profile learner -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
open MeasureTheory Set Behavioral FiniteChannel BlockContrast
open scoped NNReal ENNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {c : ℝ≥0} {ε δ γ : ℝ}

def correctedRule (P : Rule n m) (δ γ : ℝ) (k₀ : ℕ) := mixRule (5*γ/(δ/2+5*γ)) (sweep k₀) P

theorem correctedRule_cost (P : Rule n m) (safe : globallyCorrect P c ε (δ+5*γ))
    (cp : 0<c) (ep : 0<ε) (dp : 0<δ) (gp : 0<γ) {k₀ : ℕ} (kp : 0<k₀)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/(δ/2))≤(k₀:ℝ)*ε^2) :
    let M := correctedRule P δ γ k₀
    globallyCorrect M c ε δ ∧ ∀ A (E : CellLaws A c),
      expected M E ≤ expected P E+ENNReal.ofReal (10*γ*sweepLength n m k₀/δ) := by
  let t := 5*γ/(δ/2+5*γ)
  have tp : 0<t := by dsimp [t]; positivity
  have tl : t<1 := (div_lt_one (by positivity : 0<δ/2+5*γ)).mpr (by linarith)
  have balance : t*(δ/2)+(1-t)*(δ+5*γ)=δ := by dsimp [t]; field_simp; ring
  have bound : t≤10*γ/δ := by dsimp [t]; apply (div_le_div_iff₀ (by positivity) dp).mpr; nlinarith [sq_nonneg γ]
  have ok := mixed_global (sweep_global kp ep (half_pos dp) cp budget) safe (half_pos dp).le
    (show 0≤δ+5*γ by positivity) tp tl
  rw [balance] at ok
  refine ⟨ok,fun A E => ?_⟩
  change expected (mixRule t (sweep k₀) P) E≤_
  rw [mixed_expected _ _ tp tl,sweep_expected,sweepLength_eq]
  have second : ENNReal.ofReal (1-t)*expected P E ≤ expected P E := by
    calc _ ≤ 1*expected P E := mul_le_mul_right' (by simpa using ENNReal.ofReal_le_ofReal (show 1-t≤1 by linarith)) _
         _ = _ := one_mul _
  have first : ENNReal.ofReal t*(n*m*k₀:ℕ) ≤ ENNReal.ofReal (10*γ*(n*m*k₀:ℕ)/δ) := by
    rw [←ENNReal.ofReal_natCast (n*m*k₀),←ENNReal.ofReal_mul tp.le]
    apply ENNReal.ofReal_le_ofReal
    calc _ ≤ (10*γ/δ)*((n*m*k₀:ℕ):ℝ) := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)
         _ = _ := by ring
  exact (add_le_add first second).trans_eq (add_comm ..)

theorem corrected_cost (P : Rule n m) (safe : globallyCorrect P c ε (δ+5*γ))
    (cp : 0<c) (ep : 0<ε) (dp : 0<δ) (gp : 0<γ) {k₀ : ℕ} (kp : 0<k₀)
    (budget : 8*(c:ℝ)*Real.log (2*n*m/(δ/2))≤(k₀:ℝ)*ε^2) :
    ∃ M : Rule n m, globallyCorrect M c ε δ ∧ ∀ A (E : CellLaws A c),
      expected M E ≤ expected P E+ENNReal.ofReal (10*γ*sweepLength n m k₀/δ) :=
  ⟨correctedRule P δ γ k₀,correctedRule_cost P safe cp ep dp gp kp budget⟩

omit [NeZero n] [NeZero m] in
theorem normalize_rule (P : Rule n m) (t₀ : ℝ≥0∞) (tpos : 0<t₀) (tfin : t₀≠⊤)
    (floor : ∀ A : Matrix n m,t₀≤pointwise A c ε δ) (fin : ∀ A : Matrix n m,pointwise A c ε δ≠⊤)
    (f v : ℝ≥0∞) (cost : ∀ A (E : CellLaws A c),expected P E≤f*pointwise A c ε δ+v) :
    ruleRatio P c ε δ ≤ f+v/t₀ := by
  apply iSup_le; intro A
  apply (ENNReal.div_le_iff (tpos.trans_le (floor A)).ne' (fin A)).mpr
  rw [add_mul]
  apply iSup_le; intro E
  have extra : v≤v/t₀*pointwise A c ε δ :=
    (ENNReal.div_mul_cancel tpos.ne' tfin).ge.trans (mul_le_mul_left' (floor A) _)
  exact (cost A E).trans (add_le_add_left extra _)

theorem competitive_ceiling (c : ℝ≥0) (ε δ : ℝ) {t₀ : ℝ≥0∞} (pos : 0<t₀) (tfin : t₀≠⊤)
    (floor : ∀ A : Matrix n m,t₀≤pointwise A c ε δ) (fin : ∀ A : Matrix n m,pointwise A c ε δ≠⊤)
    {k₀ : ℕ} (ok : globallyCorrect (sweep k₀ : Rule n m) c ε δ) :
    competitive n m c ε δ ≤ (sweepLength n m k₀:ℕ)/t₀ := by
  apply (competitive_le ok).trans
  simpa only [zero_add] using normalize_rule (sweep k₀) t₀ pos tfin floor fin 0 (sweepLength n m k₀)
    (fun A E => by rw [zero_mul,zero_add,sweep_expected,sweepLength_eq])

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.LocalProfile
