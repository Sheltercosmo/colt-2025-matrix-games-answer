import MatrixGames.AtomicDegreeConcentration
import MatrixGames.IndependentConstraintSurplus

open MeasureTheory Set Finset Classical
open scoped ENNReal BigOperators

namespace GameUniqueness.AtomicBridge

def longSurplus (N : ℕ) (a : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    (support q).card < (tightRows A v q).card ∧ a*N ≤ ((tightRows A v q).card:ℝ)}

private theorem long_cover (μ : Measure ℝ) [IsProbabilityMeasure μ] (n K : ℕ) (a b : ℝ)
    (hb : 0 ≤ b) (hb' : b < a) (hN : (K:ℝ) ≤ (a-b)^2*(n+1)) :
    longSurplus (n+1) a ≤ᵐ[iidColumns μ (n+1)]
      (highDegrees μ (n+1) b ∪ heavySurplus n (K*(n+1)) : Set _) := by
  let N := n+1
  let m := ⌊b*(N:ℝ)⌋₊
  filter_upwards [ae_surplus_dimensions μ n] with A ha
  rintro ⟨v,p,q,hp,hq,hs,ht⟩
  by_cases hdeg : A ∈ highDegrees μ (n+1) b
  · exact Or.inl hdeg
  have hr (i : Fin N) : degree μ (A i) ≤ m := by
    apply Nat.le_floor
    exact (lt_of_not_ge fun h => hdeg (Or.inl ⟨i,h⟩)).le
  have hc (j : Fin N) : degree μ (fun i => A i j) ≤ m := by
    apply Nat.le_floor
    exact (lt_of_not_ge fun h => hdeg (Or.inr ⟨j,h⟩)).le
  obtain ⟨hk,hg⟩ := ha m hr hc v p q hp hq hs
  let k := (support q).card
  let t := (tightRows A v q).card
  let g := t-k
  have hg₀ : g+k=t := Nat.sub_add_cancel hs.le
  have hg' : (g:ℝ)+(k:ℝ)=(t:ℝ) := by exact_mod_cast hg₀
  have hm : (m:ℝ) ≤ b*N := Nat.floor_le (mul_nonneg hb (Nat.cast_nonneg N))
  have hkr : (k:ℝ) ≤ b*N := (Nat.cast_le.mpr hk).trans hm
  have hgr : (g:ℝ) ≤ b*N := (Nat.cast_le.mpr hg).trans hm
  change a*(N:ℝ) ≤ (t:ℝ) at ht
  have x : 0 ≤ (a-b)*(N:ℝ) := mul_nonneg (sub_nonneg.mpr hb'.le) (Nat.cast_nonneg N)
  have xk : (a-b)*(N:ℝ) ≤ k := by linarith
  have xg : (a-b)*(N:ℝ) ≤ g := by linarith
  have hh := mul_le_mul xk xg x (Nat.cast_nonneg k)
  have hN' : (K:ℝ) ≤ (a-b)^2*N := by simpa [N] using hN
  have low : (K:ℝ)*N ≤ k*g := (mul_le_mul_of_nonneg_right hN' (Nat.cast_nonneg N)).trans
    ((by ring : (a-b)^2*(N:ℝ)*N = ((a-b)*N)*((a-b)*N)).le.trans hh)
  exact Or.inr ⟨v,p,q,hp,hq,hs,by exact_mod_cast low⟩

/-- If the scalar law's total atom mass is below a given positive fraction,
the chance that an overdetermined optimal vertex has that fraction of tight
rows is exponentially small. No symmetry or moments are required. -/
theorem longSurplus_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ)
    (hd : (atomMass μ).toReal < a) (hD : (atomMass μ).toReal < 1) :
    ∃ c > 0, ∃ C > 0, ∀ N : ℕ, 0 < N →
      (iidColumns μ N).real (longSurplus N a) ≤ C*Real.exp (-c*N) := by
  let d := (atomMass μ).toReal
  let b := (d+a)/2
  have hd' : d < a := hd
  have hb : d < b := by dsimp [b]; linarith
  have hba : b < a := by dsimp [b]; linarith
  have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
  obtain ⟨e,he,Hdeg⟩ := highDegrees_chernoff μ b hb
  have dec := tendsto_pow_atTop_nhds_zero_of_lt_one hd₀ hD
  obtain ⟨K,hK⟩ := (dec.eventually_lt_const (by norm_num : (0:ℝ) < 1/16)).exists
  have base : 8*d^K ≤ 1/2 := by linarith
  let c := min (e/2) (Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := lt_min (half_pos he) hlog
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt ((K:ℝ)/(a-b)^2)
  let C := Real.exp (c*N₀)+4/e+1
  have h4 : 0 < 4/e := by positivity
  refine ⟨c,hc,C,by dsimp [C]; positivity,?_⟩
  rintro (_|n) hn
  · omega
  let N := n+1
  let P := iidColumns μ N
  haveI : IsProbabilityMeasure P := by dsimp [P,iidColumns]; infer_instance
  change P.real (longSurplus N a) ≤ C*Real.exp (-c*(N:ℝ))
  by_cases hN : N < N₀
  · have h₁ : 1 ≤ Real.exp (c*N₀)*Real.exp (-c*(N:ℝ)) := by
      rw [←Real.exp_add,Real.one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN.le : (N:ℝ) ≤ N₀) hc.le]
    apply (measureReal_le_one (μ := P)).trans (h₁.trans _)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    dsimp [C]
    linarith
  have hlen : (K:ℝ) ≤ (a-b)^2*(n+1) := by
    have hlarge := hN₀.le.trans (Nat.cast_le.mpr (Nat.le_of_not_gt hN) : (N₀:ℝ) ≤ N)
    have h := (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hba))).mp hlarge
    simpa [N,mul_comm] using h
  have hcover := measure_mono_ae (long_cover μ n K a b (hd₀.trans hb.le) hba hlen)
  have hreal := ENNReal.toReal_mono (measure_ne_top P _) hcover
  have hsum := hreal.trans (measureReal_union_le (μ := P) _ _)
  have hheavy : P.real (heavySurplus n (K*N)) ≤ (1/2:ℝ)^N := by
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (ENNReal.pow_ne_top (measure_ne_top μ (atomSet μ)))) (heavySurplus_le μ n (K*N))
    apply H.trans
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow]
    change ((8:ℝ≥0∞).toReal)^N*d^(K*N) ≤ (1/2:ℝ)^N
    rw [pow_mul,←mul_pow]
    norm_num
    exact pow_le_pow_left₀ (by positivity) base N
  have hhalf : (1/2:ℝ)^N ≤ Real.exp (-c*(N:ℝ)) := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num)]; ring,
      ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right (e/2) (Real.log 2)) (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]
  have hfreq : Real.exp (-(e/2)*(N:ℝ)) ≤ Real.exp (-c*(N:ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left (e/2) (Real.log 2)) (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]
  have hdeg := Hdeg n
  have hk := linear_mul_exp_le (N:ℝ) e he
  change P.real (highDegrees μ N b) ≤ 2*((n:ℝ)+1)*Real.exp (-e*((n:ℝ)+1)) at hdeg
  have hdeg' : P.real (highDegrees μ N b) ≤ (4/e)*Real.exp (-c*(N:ℝ)) := by
    have HH := hk.trans (mul_le_mul_of_nonneg_left hfreq (by positivity))
    rw [show ((n:ℝ)+1) = (N:ℝ) by simp [N]] at hdeg
    calc
      _ ≤ 2*((N:ℝ)*Real.exp (-e*(N:ℝ))) := hdeg.trans_eq (by ring)
      _ ≤ 2*((2/e)*Real.exp (-c*(N:ℝ))) := mul_le_mul_of_nonneg_left HH (by norm_num)
      _ = _ := by ring
  have h₁ := hsum.trans (add_le_add hdeg' (hheavy.trans hhalf))
  apply h₁.trans
  dsimp [C]
  nlinarith [mul_nonneg (Real.exp_pos (c*N₀)).le (Real.exp_pos (-c*(N:ℝ))).le]

end GameUniqueness.AtomicBridge
