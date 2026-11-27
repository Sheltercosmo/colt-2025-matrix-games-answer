import MatrixGames.EquilibriumCertificates.RationalEquilibriumTests
import MatrixGames.EquilibriumCertificates.RademacherTraceBound

/-! A dimension-controlled empirical error bound for any finite board family. -/
namespace GameUniqueness.EquilibriumCertificates.ReportLottery
open Residual Contraction MeasureTheory Finset Set Filter Real
open scoped BigOperators ENNReal
noncomputable section
variable {n m N : ℕ} {T : Type*} [Fintype T] [Nonempty T]
open Classical in
def bit (A : Fin n → Fin m → ℝ) (ε : ℝ) (x : Report n m) : ℝ :=
  if x ∈ errors A ε then 1 else 0

theorem bit_indicator (A : Fin n → Fin m → ℝ) (ε : ℝ) :
    bit A ε = (errors A ε).indicator (fun _ => (1:ℝ)) := by
  classical
  ext x; by_cases h : x∈errors A ε <;> simp [bit,h]

def orient (b : Bool) (z : ℝ) := if b then z else -z

def centered (μ : Measure (Report n m)) (A : T → Fin n → Fin m → ℝ) (ε : ℝ)
    (s : T × Bool) (x : Report n m) :=
  orient s.2 (bit (A s.1) ε x - μ.real (errors (A s.1) ε))

def traceCount (n m N : ℕ) := 2*(2*N*(n+m)+1)^(n*m+1)

theorem ghost_maximum (μ : Measure (Report n m)) (A : T → Fin n → Fin m → ℝ) (ε : ℝ)
    (w : Fin N → Report n m × Report n m) (u rate : ℝ) (hr : 0<rate) :
    signMean peak (List.ofFn fun i s => centered μ A ε s (w i).1 - centered μ A ε s (w i).2) 0
      ≤ u + traceCount n m N*exp (-rate*u+N*rate^2/2)/rate := by
  classical
  let r (z : Fin N × Bool) := if z.2 then (w z.1).1 else (w z.1).2
  let label (p : Finset (Fin N × Bool)) (z : Fin N × Bool) : ℝ := if z∈p then 1 else 0
  let read (t : Finset (Fin N × Bool) × Bool) (i : Fin N) :=
    orient t.2 (label t.1 (i,true)-label t.1 (i,false))
  let W := ((errorTraces r ε).product (univ : Finset Bool)).image read
  have lab (B) (z : Fin N × Bool) : label (errorMask r B ε) z = bit B ε (r z) := by
    simp [label,bit,errorMask,errors]
  have hit (s : T × Bool) : (fun i => centered μ A ε s (w i).1 - centered μ A ε s (w i).2)∈W := by
    refine mem_image.mpr ⟨(errorMask r (A s.1) ε,s.2),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,rfl⟩,mem_univ _⟩,?_⟩
    funext i
    simp only [read,lab,centered]
    cases h : s.2 <;> simp [r,orient,h]
  have wb (z) (hz : z∈W) (i : Fin N) : |z i|≤1 := by
    obtain ⟨⟨p,b⟩,_,rfl⟩ := mem_image.mp hz
    unfold read label orient
    cases b <;> split_ifs <;> norm_num
  have wc : W.card ≤ traceCount n m N := by
    apply card_image_le.trans
    apply (Finset.card_product (errorTraces r ε) (univ : Finset Bool)).le.trans
    have hh := error_growth r ε
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hh
    simp only [card_univ,Fintype.card_bool,traceCount]
    rw [Nat.mul_comm N 2] at hh
    simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_right 2 hh
  exact (sign_mean_peak_bound _ _ hit wb u rate hr).trans (by gcongr)

omit [Fintype T] [Nonempty T] in
theorem centered_measurable (μ : Measure (Report n m)) (A : T → Fin n → Fin m → ℝ) (ε : ℝ) (s : T×Bool) :
    Measurable (centered μ A ε s) := by
  have h := (measurable_const.indicator (measurable_errors (A s.1) ε) (f:=fun _ => (1:ℝ))).sub_const (μ.real (errors (A s.1) ε))
  change Measurable (fun x => centered μ A ε s x)
  cases b : s.2 <;> simp only [centered,orient,b,Bool.false_eq_true,if_false,if_true,bit_indicator]
  · exact h.neg
  · exact h

omit [Fintype T] [Nonempty T] in
theorem centered_integrable (μ : Measure (Report n m)) [IsProbabilityMeasure μ] (A : T → Fin n → Fin m → ℝ) (ε : ℝ) (s : T×Bool) :
    Integrable (centered μ A ε s) μ := by
  have h := ((integrable_const (μ:=μ) (1:ℝ)).indicator (measurable_errors (A s.1) ε)).sub (integrable_const (μ.real (errors (A s.1) ε)))
  change Integrable (fun x => centered μ A ε s x) μ
  cases b : s.2 <;> simp only [centered,orient,b,Bool.false_eq_true,if_false,if_true,bit_indicator]
  · exact h.neg
  · exact h

omit [Fintype T] [Nonempty T] in
theorem centered_zero (μ : Measure (Report n m)) [IsProbabilityMeasure μ] (A : T → Fin n → Fin m → ℝ) (ε : ℝ) (s : T×Bool) :
    ∫ x, centered μ A ε s x ∂μ = 0 := by
  have me := measurable_errors (A s.1) ε
  cases h : s.2 <;> simp only [centered,orient,h,Bool.false_eq_true,if_false,if_true,bit_indicator,
    integral_neg,integral_sub ((integrable_const _).indicator me) (integrable_const _),
    integral_indicator_const _ me,integral_const,measureReal_univ_eq_one,one_smul,smul_eq_mul,mul_one,one_mul,sub_self,neg_zero]

theorem finite_peak_expectation (μ : Measure (Report n m)) [IsProbabilityMeasure μ]
    (A : T → Fin n → Fin m → ℝ) (ε : ℝ) (u rate : ℝ) (hu : 0≤u) (hr : 0<rate) :
    (∫ x : Fin N → Report n m, peak (fun s => ∑ i, centered μ A ε s (x i)) ∂Measure.pi (fun _ => μ))
      ≤ u + traceCount n m N*exp (-rate*u+N*rate^2/2)/rate := by
  have sym := paired_symmetrization (n:=N) μ _ (centered_measurable μ A ε)
    (centered_integrable μ A ε) 0 (fun t => (centered_zero μ A ε t).le)
  rw [mul_zero,zero_add] at sym
  apply sym.trans
  by_cases hi : Integrable (fun w : Fin N → Report n m × Report n m =>
      signMean peak (List.ofFn fun i t => centered μ A ε t (w i).1-centered μ A ε t (w i).2) 0) (Measure.pi fun _ => μ.prod μ)
  · have h := integral_mono hi (integrable_const _) (fun w => ghost_maximum μ A ε w u rate hr)
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using h
  · rw [integral_undef hi]
    positivity

end
end GameUniqueness.EquilibriumCertificates.ReportLottery
