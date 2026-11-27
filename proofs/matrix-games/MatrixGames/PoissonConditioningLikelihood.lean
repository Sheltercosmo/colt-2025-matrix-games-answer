import MatrixGames.MarkedOptimalSupport
import MatrixGames.MarkedSupportPoissonization
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Local probabilities for the exact two-dimensional Poisson bridge that
conditions the marked iid board on its original size. -/
namespace GameUniqueness.PoissonBridge
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

private theorem log_cubic {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.log (1+x) - (x-x^2/2)| ≤ |x|^3 := by
  have h : ‖(x:ℂ)‖ < 1 := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
  have bound := Complex.norm_log_sub_logTaylor_le 2 h
  have poly : Complex.logTaylor (2+1) (x:ℂ) = (x:ℂ)-(x:ℂ)^2/2 := by
    simp [Complex.logTaylor,Finset.sum_range_succ]; ring
  rw [poly,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_log (by linarith [(abs_le.mp hx).1]),
    ←Complex.ofReal_pow,←Complex.ofReal_ofNat,←Complex.ofReal_div,←Complex.ofReal_sub,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at bound
  apply bound.trans
  have hden : 0<1-|x| := by linarith
  rw [←div_eq_mul_inv,div_div,div_le_iff₀ (by positivity)]
  norm_num1; exact le_mul_of_one_le_right (by positivity) (by linarith)

private theorem point_exact (u : ℕ) (hu : 0<u) (rate : ℝ≥0) (hRate : 0<rate)
    (x : ℝ) (hx : (rate:ℝ) = u*(1+x)) :
    Real.sqrt (2*(u:ℝ))*poissonPMFReal rate u =
      Real.exp ((u:ℝ)*(Real.log (1+x)-x)) / Stirling.stirlingSeq u := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hx' : 0 < 1+x := pos_of_mul_pos_right (hx ▸ (show 0<(rate:ℝ) from hRate)) hu'.le
  have hex : Real.exp ((u:ℝ)*(Real.log (1+x)-x)) =
      (1+x)^u * Real.exp (-(u*x)) := by
    rw [mul_sub,Real.exp_sub,Real.exp_nat_mul,Real.exp_log hx',Real.exp_neg,div_eq_mul_inv]
  rw [poissonPMFReal,Stirling.stirlingSeq,hex,hx,mul_pow,div_pow,←Real.exp_nat_mul]
  have e : Real.exp (-(u*(1+x):ℝ)) = Real.exp (-(u*x))/Real.exp ((u:ℝ)*1) := by
    rw [←Real.exp_sub]; ring_nf
  rw [e]
  field_simp
  ring

/-- One-dimensional Poisson local central limit theorem along all central
sequences, with the rate allowed to vary independently of the target integer. -/
theorem local_point (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) (l : ℕ → ℝ≥0)
    (t : ℝ) (hz : Tendsto (fun n => ((l n:ℝ)-u n)/Real.sqrt (u n)) atTop (𝓝 t)) :
    Tendsto (fun n => Real.sqrt (2*(u n:ℝ))*poissonPMFReal (l n) (u n)) atTop
      (𝓝 (Real.exp (-(t^2)/2) / Real.sqrt Real.pi)) := by
  let z := fun n => ((l n:ℝ)-u n)/Real.sqrt (u n)
  let x := fun n => z n / Real.sqrt (u n)
  have sqtop : Tendsto (fun n => Real.sqrt (u n)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hu)
  have xzero : Tendsto x atTop (𝓝 0) := hz.div_atTop sqtop
  have good : ∀ᶠ n in atTop, 0 < u n ∧ |x n| ≤ 1/2 :=
    (hu.eventually_gt_atTop 0).and (xzero.abs.eventually_le_const (by norm_num))
  have hs n (h : 0 < u n) : (u n:ℝ)*x n = (l n:ℝ)-u n ∧ (u n:ℝ)*(x n)^2=(z n)^2 := by
    have hh : 0 < (u n:ℝ) := by exact_mod_cast h
    have hs := Real.sq_sqrt hh.le
    have hn := (Real.sqrt_pos.mpr hh).ne'
    constructor
    · dsimp [x,z]; field_simp
    · dsimp only [x]; field_simp
  have rem : Tendsto (fun n => (u n:ℝ)*(Real.log (1+x n)-(x n-(x n)^2/2))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _
      (show Tendsto (fun n => (z n)^2 * |x n|) atTop (𝓝 0) from by simpa using (hz.pow 2).mul xzero.abs)
    filter_upwards [good] with n h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (u n:ℝ)*|x n|^3 := mul_le_mul_of_nonneg_left (log_cubic h.2) (Nat.cast_nonneg _)
      _ = _ := by rw [pow_succ,←mul_assoc,sq_abs,(hs n h.1).2]
  have exponent : Tendsto (fun n => (u n:ℝ)*(Real.log (1+x n)-x n)) atTop (𝓝 (-(t^2)/2)) := by
    rw [show -(t^2)/2 = 0-t^2/2 by ring]
    apply (rem.sub ((hz.pow 2).div_const 2)).congr'
    filter_upwards [good] with n h
    change (u n:ℝ)*_ - (z n)^2/2 = _
    rw [←(hs n h.1).2]; ring
  have H := (Real.continuous_exp.continuousAt.tendsto.comp exponent).div
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hu) (Real.sqrt_pos.mpr Real.pi_pos).ne'
  apply H.congr'
  filter_upwards [good] with n h
  have pos : 0 < (u n:ℝ) := by exact_mod_cast h.1
  have eq : (l n:ℝ) = (u n:ℝ)*(1+x n) := by linarith only [(hs n h.1).1]
  exact (point_exact _ h.1 _ (show 0 < (l n:ℝ) from eq ▸ mul_pos pos (by linarith [(abs_le.mp h.2).1])) _ eq).symm

/-- The conditioning likelihood in one coordinate, with its original
point probability in the denominator. -/
theorem local_ratio (N u : ℕ → ℕ) (hN : Tendsto N atTop atTop) (l : ℕ → ℝ≥0)
    (v : ℝ) (hv : 0<v) (hu : Tendsto (fun n => (u n:ℝ)/N n) atTop (𝓝 v))
    (t : ℝ) (hz : Tendsto (fun n => ((l n:ℝ)-u n)/Real.sqrt (N n)) atTop (𝓝 t)) :
    Tendsto (fun n => poissonPMFReal (l n) (u n) / poissonPMFReal (N n) (N n)) atTop
      (𝓝 (Real.exp (-(t^2)/(2*v)) / Real.sqrt v)) := by
  have eN := hN.eventually_gt_atTop 0
  have grow : Tendsto u atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (hu.pos_mul_atTop hv (tendsto_natCast_atTop_atTop.comp hN)).congr'
    filter_upwards [eN] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
  have eu := grow.eventually_gt_atTop 0
  have ratio := Real.continuous_sqrt.continuousAt.tendsto.comp hu
  have sqv := (Real.sqrt_pos.mpr hv).ne'
  have hz' : Tendsto (fun n => ((l n:ℝ)-u n)/Real.sqrt (u n)) atTop (𝓝 (t/Real.sqrt v)) := by
    apply (hz.div ratio sqv).congr'
    filter_upwards [eN,eu] with n hn hh
    change _ / Real.sqrt ((u n:ℝ)/N n) = _
    rw [Real.sqrt_div (by positivity)]
    have h1 : 0 < (N n:ℝ) := by exact_mod_cast hn
    have h2 : 0 < (u n:ℝ) := by exact_mod_cast hh
    field_simp
  have Z : Tendsto (fun n => (((N n:ℝ≥0):ℝ)-N n)/Real.sqrt (N n)) atTop (𝓝 0) := by simp
  have D := local_point N hN (fun n => N n) 0 Z
  have P := local_point u grow l (t/Real.sqrt v) hz'
  have Q := (P.div D (by positivity)).div ratio sqv
  have target : (Real.exp (-((t / Real.sqrt v)^2)/2)/Real.sqrt Real.pi) /
      (Real.exp (-(0^2)/2)/Real.sqrt Real.pi) / Real.sqrt v =
        Real.exp (-(t^2)/(2*v))/Real.sqrt v := by
    have hs := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [div_pow,Real.sq_sqrt hv.le,show -(t^2/v)/2= -(t^2)/(2*v) by ring]
    norm_num
    field_simp
  rw [←target]
  apply Q.congr'
  filter_upwards [eN,eu] with n hn hh
  change (Real.sqrt (2*(u n:ℝ))*poissonPMFReal (l n) (u n)) /
    (Real.sqrt (2*(N n:ℝ))*poissonPMFReal (N n) (N n)) / Real.sqrt ((u n:ℝ)/N n) = _
  simp only [Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_mul (show 0≤(2:ℝ) by norm_num)]
  have h1 : 0 < (N n:ℝ) := by exact_mod_cast hn
  have h2 : 0 < (u n:ℝ) := by exact_mod_cast hh
  have hden : 0 < poissonPMFReal (N n) (N n) := poissonPMFReal_pos (by exact_mod_cast hn)
  field_simp [(Real.sqrt_pos.mpr h1).ne',(Real.sqrt_pos.mpr h2).ne',
    (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne',hden.ne']
  ring

/-- On every convergent central sequence of the two scores, the two-point
likelihood tends to its Gaussian tilt. Bracketing the median forces the
unused fraction to one half; its convergence is not an extra hypothesis. -/
theorem local_square_likelihood (N u : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (f g : ℕ → ℝ≥0) (bracket : ∀ n, min (f n:ℝ) (g n:ℝ) ≤ 1/2 ∧ 1/2 ≤ max (f n:ℝ) (g n:ℝ))
    (a b : ℝ) (F : Tendsto (fun n => ((N n:ℝ)*f n-u n)/Real.sqrt (N n)) atTop (𝓝 a))
    (G : Tendsto (fun n => ((N n:ℝ)*g n-u n)/Real.sqrt (N n)) atTop (𝓝 b)) :
    Tendsto (fun n => (poissonPMFReal ((N n:ℝ≥0)*f n) (u n) *
      poissonPMFReal ((N n:ℝ≥0)*g n) (u n))/(poissonPMFReal (N n) (N n))^2) atTop
      (𝓝 (2*Real.exp (-(a^2+b^2)))) := by
  have sqtop : Tendsto (fun n => Real.sqrt (N n)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)
  have dev (h : ℕ → ℝ≥0) (t : ℝ)
      (H : Tendsto (fun n => ((N n:ℝ)*h n-u n)/Real.sqrt (N n)) atTop (𝓝 t)) :
      Tendsto (fun n => (h n:ℝ)-(u n:ℝ)/N n) atTop (𝓝 0) := by
    apply (H.div_atTop sqtop).congr'
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    have hn' : 0 < (N n:ℝ) := by exact_mod_cast hn
    change _ / Real.sqrt (N n) / Real.sqrt (N n) = _
    rw [div_div,←sq,Real.sq_sqrt hn'.le]
    field_simp; ring
  have df := dev f a F
  have dg := dev g b G
  have hu : Tendsto (fun n => (u n:ℝ)/N n) atTop (𝓝 (1/2)) := by
    have lemin := (tendsto_const_nhds (x := (1:ℝ)/2)).sub (df.max dg)
    have lemax := (tendsto_const_nhds (x := (1:ℝ)/2)).sub (df.min dg)
    simp only [max_self,min_self,sub_zero] at lemin lemax
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lemin lemax (fun n => ?_) (fun n => ?_)
    · dsimp; rw [max_sub_sub_right]; linarith only [(bracket n).2]
    · dsimp; rw [min_sub_sub_right]; linarith only [(bracket n).1]
  have H := (local_ratio N u hN (fun n => (N n:ℝ≥0)*f n) _ (by norm_num) hu a F).mul
      (local_ratio N u hN (fun n => (N n:ℝ≥0)*g n) _ (by norm_num) hu b G)
  have target : Real.exp (-(a^2)/(2*(1/2)))/Real.sqrt (1/2) *
      (Real.exp (-(b^2)/(2*(1/2)))/Real.sqrt (1/2)) = 2*Real.exp (-(a^2+b^2)) := by
    rw [div_mul_div_comm,←sq,Real.sq_sqrt (by norm_num),← Real.exp_add]
    norm_num; ring_nf
  rw [←target]
  exact H.congr' (.of_forall fun n => by dsimp; ring)

noncomputable def score (N u : ℕ) (f : ℝ≥0) : ℝ :=
  ((N:ℝ)*f-u)/Real.sqrt N

noncomputable def likelihood (N u : ℕ) (f g : ℝ≥0) : ℝ :=
  (poissonPMFReal ((N:ℝ≥0)*f) u * poissonPMFReal ((N:ℝ≥0)*g) u) /
    (poissonPMFReal N N)^2

noncomputable def tilt (z : ℝ × ℝ) : ℝ := 2 * Real.exp (-(z.1^2+z.2^2))

/-- The compact-uniform estimate is valid simultaneously over every
integer unused count and every admissible pair of pass probabilities. -/
theorem likelihood_uniform (B ε : ℝ) (hε : 0<ε) : ∀ᶠ N : ℕ in atTop,
    ∀ (u : ℕ) (f g : ℝ≥0), min (f:ℝ) (g:ℝ) ≤ 1/2 → 1/2 ≤ max (f:ℝ) (g:ℝ) →
    |score N u f| ≤ B → |score N u g| ≤ B →
    |likelihood N u f g - tilt (score N u f,score N u g)| < ε := by
  by_contra h
  rw [eventually_atTop] at h
  push_neg at h
  choose N hn u f g hlo hhi hf hg bad using h
  have grow : Tendsto N atTop atTop := tendsto_atTop_mono hn tendsto_id
  let X := fun n => (score (N n) (u n) (f n), score (N n) (u n) (g n))
  have bounded (n) : X n ∈ (Icc (-B) B) ×ˢ (Icc (-B) B) := ⟨abs_le.mp (hf n),abs_le.mp (hg n)⟩
  obtain ⟨x,_,s,mono,conv⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq bounded
  have c1 : Tendsto (fun n => (X (s n)).1) atTop (𝓝 x.1) := continuous_fst.continuousAt.tendsto.comp conv
  have c2 : Tendsto (fun n => (X (s n)).2) atTop (𝓝 x.2) := continuous_snd.continuousAt.tendsto.comp conv
  have H := local_square_likelihood (N ∘ s) (u ∘ s) (grow.comp mono.tendsto_atTop)
    (f ∘ s) (g ∘ s) (fun n => ⟨hlo _,hhi _⟩) x.1 x.2 c1 c2
  have cont : Continuous tilt := by unfold tilt; fun_prop
  have L := H.sub (cont.continuousAt.tendsto.comp conv)
  change Tendsto (fun n => likelihood (N (s n)) (u (s n)) (f (s n)) (g (s n)) -
    tilt (X (s n))) atTop (𝓝 (tilt x - tilt x)) at L
  rw [sub_self] at L
  have near := L.abs.eventually_lt_const (by simpa using hε)
  obtain ⟨n,h⟩ := near.exists
  exact (not_lt_of_ge (bad (s n))) h

end GameUniqueness.PoissonBridge
