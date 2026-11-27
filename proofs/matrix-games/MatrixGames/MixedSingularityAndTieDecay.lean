import MatrixGames.MixedMatrixSingularityBounds

/-! Exponential square nonsingularity for a mixture with any positive diffuse
mass, and the resulting exponential tie rate under symmetry. -/

open MeasureTheory Set Finset Classical
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge

theorem singleton_le_atomMass (μ : Measure ℝ) (x : ℝ) : μ {x} ≤ atomMass μ := by
  by_cases hx : x ∈ atomSet μ
  · exact measure_mono (singleton_subset_iff.mpr hx)
  · exact (le_of_not_gt hx).trans (zero_le _)

set_option maxHeartbeats 900000 in
/-- A square iid matrix is nonsingular with exponentially high probability
whenever the total point mass of its entry law is strictly below one. -/
theorem square_singular_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hd : (atomMass μ).toReal < 1) :
    ∃ c > 0, ∃ C > 0, ∀ N : ℕ,
      (iidColumns μ N).real (TieRates.singular N) ≤ C*Real.exp (-c*N) := by
  let d := (atomMass μ).toReal
  let b := (1+d)/2
  have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
  have hd' : d < 1 := hd
  have hdb : d ≤ b := by dsimp [b]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hb₁ : b < 1 := by dsimp [b]; linarith
  let a := ENNReal.ofReal b
  have ha : a < 1 := by simpa [a] using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ))).mpr hb₁
  have ht : atomMass μ ≤ a := by
    exact (ENNReal.ofReal_toReal (show atomMass μ ≠ ⊤ from measure_ne_top μ (atomSet μ))).symm.le.trans
      (ENNReal.ofReal_le_ofReal hdb)
  let rate := -Real.log b
  have hrate : 0 < rate := neg_pos.mpr (Real.log_neg hb hb₁)
  have hpow (k : ℕ) : b^k = Real.exp (-rate*(k:ℝ)) := by
    rw [← Real.exp_log hb,←Real.exp_nat_mul]
    congr 1
    dsimp [rate]
    ring
  obtain ⟨δ,hδ,Hδ⟩ := small_entropy (rate/4) (by positivity)
  let θ := min δ (1/2:ℝ)
  have hθ : 0 < θ := lt_min hδ (by norm_num)
  let c := min (rate/4) (rate*θ/2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let C := 1+1/(1-b)+Real.exp rate*(2/(rate*θ))
  have h₁ : 0 < 1/(1-b) := one_div_pos.mpr (sub_pos.mpr hb₁)
  have h₂ : 0 < Real.exp rate*(2/(rate*θ)) := by positivity
  refine ⟨c,hc,C,by dsimp [C]; linarith,?_⟩
  rintro (_|n)
  · haveI : IsProbabilityMeasure (iidColumns μ 0) := by dsimp [iidColumns]; infer_instance
    simpa [C] using ((measureReal_le_one (μ := iidColumns μ 0) (s := TieRates.singular 0)).trans
      (by dsimp [C]; linarith : (1:ℝ) ≤ C))
  let N := n+1
  let K := ⌊θ*(N:ℝ)⌋₊
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hK : (K:ℝ) ≤ θ*N := Nat.floor_le (mul_nonneg hθ.le hN)
  have hK' : θ*(N:ℝ) < K+1 := Nat.lt_floor_add_one _
  have hKN : (K:ℝ) ≤ (1/2)*(N:ℝ) := hK.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN)
  have hkn : K ≤ N := by exact_mod_cast (show (K:ℝ) ≤ N by linarith)
  let B := maskBall (∅ : Finset (Fin N)) K
  have hB : (B.card:ℝ) ≤ Real.exp ((rate/4)*N) :=
    Hδ N K ∅ (hK.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN))
  let P := iidColumns μ N
  haveI : IsProbabilityMeasure P := by dsimp [iidColumns,P]; infer_instance
  have F := singular_at_size μ n K a ha (fun x => (singleton_le_atomMass μ x).trans ht)
  have hf : P (TieRates.singular N) ≤ B.card * (a^(N-K+1)/(1-a)) + N*a^K :=
    F.trans (add_le_add_left (mul_le_mul_left' (pow_le_pow_left' ht K) _) _)
  have afin : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have invfin : (1-a)⁻¹ ≠ ⊤ := by simp [ne_of_gt (tsub_pos_of_lt ha)]
  have fin : (B.card:ℝ≥0∞) * (a^(N-K+1)/(1-a)) + N*a^K ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp)
      (by rw [div_eq_mul_inv]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top afin) invfin),
      ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top afin)⟩
  have H := ENNReal.toReal_mono fin hf
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp fin).1 (ENNReal.add_ne_top.mp fin).2,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le ha.le ENNReal.one_ne_top,ENNReal.toReal_one,
    show a.toReal=b from ENNReal.toReal_ofReal hb.le] at H
  change P.real (TieRates.singular N) ≤ C*Real.exp (-c*(N:ℝ))
  apply H.trans
  simp only [ENNReal.toReal_natCast]
  have first : (B.card:ℝ)* (b^(N-K+1)/(1-b)) ≤ (1/(1-b))*Real.exp (-c*N) := by
    rw [hpow]
    have hgap : (N:ℝ)/2 ≤ ((N-K+1:ℕ):ℝ) := by
      rw [Nat.cast_add (N-K) 1,Nat.cast_sub hkn,Nat.cast_one]
      linarith
    have hx := mul_le_mul hB (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hgap (neg_nonpos.mpr hrate.le))) (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← Real.exp_add] at hx
    have hyy := mul_le_mul_of_nonneg_right (min_le_left (rate/4) (rate*θ/2)) hN
    have hy : (rate/4)*N + -rate*((N:ℝ)/2) ≤ -c*N := by dsimp [c]; linarith
    have z := div_le_div_of_nonneg_right (hx.trans (Real.exp_le_exp.mpr hy)) (sub_pos.mpr hb₁).le
    simpa [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using z
  have second : (N:ℝ)*b^K ≤ Real.exp rate*(2/(rate*θ))*Real.exp (-c*N) := by
    rw [hpow]
    have hz : -rate*(K:ℝ) ≤ rate+ -(rate*θ)*(N:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hK'.le hrate.le]
    have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hN
    rw [Real.exp_add] at he
    have hc' := mul_le_mul_of_nonneg_right (min_le_right (rate/4) (rate*θ/2)) hN
    have hfinal : -(rate*θ/2)*(N:ℝ) ≤ -c*N := by dsimp [c]; linarith
    have HH := (linear_mul_exp_le (N:ℝ) (rate*θ) (mul_pos hrate hθ)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfinal) (by positivity))
    calc
      _ ≤ Real.exp rate*((N:ℝ)*Real.exp (-(rate*θ)*(N:ℝ))) := he.trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_of_nonneg_left HH (Real.exp_pos _).le).trans_eq (by ring)
  exact (add_le_add first second).trans (by dsimp [C]; nlinarith [Real.exp_pos (-c*(N:ℝ))])

/-- Transfer exponential square singularity decay to the original game's tie probability. -/
theorem tie_exponential_of_singularity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (H : ∃ c > 0, ∃ C > 0, ∀ N : ℕ,
      (iidColumns μ N).real (TieRates.singular N) ≤ C*Real.exp (-c*N)) :
    ∃ c > 0, ∃ C > 0, ∀ (N : ℕ) (hn : 0 < N),
      (iidColumns μ N).real {A | boardValue hn A = 0} ≤ C*Real.exp (-c*N) := by
  obtain ⟨c,hc,C,hC,HS⟩ := H
  let r := Real.exp (-c)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  let b := (1+r)/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b < 1 := by dsimp [b]; linarith
  have powers (n : ℕ) : Real.exp (-c*n) = r^n := by
    rw [show r = Real.exp (-c) from rfl,←Real.exp_nat_mul]
    congr 1
    ring
  have hs (n : ℕ) : iidColumns μ n (TieRates.singular n) ≤
      ENNReal.ofReal C*(ENNReal.ofReal r)^n := by
    haveI : IsProbabilityMeasure (iidColumns μ n) := by dsimp [iidColumns]; infer_instance
    rw [←ENNReal.ofReal_pow hr.le,←ENNReal.ofReal_mul hC.le,
      ←ENNReal.ofReal_toReal (measure_ne_top (iidColumns μ n) (TieRates.singular n))]
    exact ENNReal.ofReal_le_ofReal ((HS n).trans_eq (by rw [powers]))
  refine ⟨-Real.log b,neg_pos.mpr (Real.log_neg hb hb'),8*C,by positivity,?_⟩
  intro N hn
  have H := TieRates.tie_le_of_square_singularity μ sym (ENNReal.ofReal C) (ENNReal.ofReal r) hs hn
  have hf : (8:ℝ≥0∞)*ENNReal.ofReal C*((1+ENNReal.ofReal r)/2)^N ≠ ⊤ := by
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    apply ENNReal.pow_ne_top
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩)
      (by simp)
  have bd := ENNReal.toReal_mono hf H
  apply bd.trans_eq
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_div,
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_one,
    ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal hC.le,neg_neg]
  norm_num only [ENNReal.toReal_ofNat]
  change 8*C*b^N = 8*C*Real.exp (Real.log b*N)
  congr 1
  rw [mul_comm,Real.exp_nat_mul,Real.exp_log hb]

/-- The central atom of the square game value is exponentially small for
every symmetric iid entry law with a nonzero diffuse component. -/
theorem mixed_tie_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (atomMass μ).toReal < 1) :
    ∃ c > 0, ∃ C > 0, ∀ (N : ℕ) (hn : 0 < N),
      (iidColumns μ N).real {A | boardValue hn A = 0} ≤ C*Real.exp (-c*N) :=
  tie_exponential_of_singularity μ sym (square_singular_exponential μ hd)

end GameUniqueness.AtomicBridge
