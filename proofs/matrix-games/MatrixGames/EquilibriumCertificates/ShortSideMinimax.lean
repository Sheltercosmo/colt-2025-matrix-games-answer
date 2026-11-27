import MatrixGames.EquilibriumCertificates.ShortSideSolver
import MatrixGames.EquilibriumCertificates.MinimaxConfidenceTheorem

/-! # Minimax learning with a fixed shorter side -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory Real ThinSampling
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

def shortSideBase (n m : ℕ) (c ε : ℝ) :=
  (n:ℝ)*m*min n m*(1+c/ε^2*(min n m:ℕ)^2*log (2*(min n m:ℕ)))

private theorem ordered_baseline (mn : m≤n) {ε : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) :
    minimax n m c ε (1/10) ≤ 2048*ENNReal.ofReal (shortSideBase n m c ε) := by
  let r := ε/(4*m)
  have mp : 0<(m:ℝ) := by exact_mod_cast NeZero.pos m
  have mm : (1:ℝ)≤m := by exact_mod_cast NeZero.pos m
  have rp : 0<r := by dsimp [r]; positivity
  have acc : 2*((m:ℝ)+1)*r≤ε := by
    dsimp [r]; rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<4*(m:ℝ))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right mm he.le]
  let D := tuned n m ((c:ℝ)/r^2)
  let base := sweep (n:=n) (m:=m) 1
  have ok := solver_correct hc rp acc base
  refine (iInf_le _ ⟨solver D base,ok⟩).trans (iSup_le fun A => iSup_le fun E => ?_)
  rw [actual_solver_cost]
  have cr : 0<(c:ℝ) := hc
  have time := tuned_horizon mn (show 0<(c:ℝ)/r^2 by positivity)
  change (horizon D n m:ℝ)≤_ at time
  have eq : (c:ℝ)/r^2=16*((c:ℝ)/ε^2)*(m:ℝ)^2 := by dsimp [r]; field_simp; ring
  rw [eq] at time
  have lim : (horizon D n m:ℝ)≤2048*shortSideBase n m c ε := by
    dsimp [shortSideBase]; rw [min_eq_right mn]
    nlinarith only [time,(show 0≤(n:ℝ)*m^2 by positivity)]
  simpa only [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2048),ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal lim

omit [NeZero n] [NeZero m] in
theorem minimax_dual_dimensions (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) :
    minimax n m c ε δ=minimax m n c ε δ := by
  have side (n m : ℕ) : minimax n m c ε δ≤minimax m n c ε δ := by
    apply le_iInf; intro P
    apply (iInf_le _ ⟨dualRule P.val,dual_correct P.property⟩).trans
    apply iSup_le; intro B; apply iSup_le; intro E; rw [dual_expected]
    exact (le_iSup (fun E : CellLaws (dual B) c => expected P.val E) _).trans
      (le_iSup (fun A => ⨆ E : CellLaws A c,expected P.val E) _)
  exact le_antisymm (side n m) (side m n)

theorem short_side_baseline {ε : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) :
    minimax n m c ε (1/10) ≤ 2048*ENNReal.ofReal (shortSideBase n m c ε) := by
  rcases le_total m n with mn|nm
  · exact ordered_baseline mn hc he
  · have eq : shortSideBase m n c ε=shortSideBase n m c ε := by dsimp [shortSideBase]; rw [min_comm m n,mul_comm (m:ℝ) n]
    rw [minimax_dual_dimensions,←eq]
    exact ordered_baseline nm hc he

def shortSideFactor (s : ℕ) : ℝ := 1+(s:ℝ)+(s:ℝ)^4*log (2*s)

/-- An explicit constant for each fixed shorter dimension, independent
of the longer side, tolerance, and sub-Gaussian proxy. -/
theorem fixed_short_side_baseline {ε : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) :
    minimax n m c ε (1/10) ≤ (2048*ENNReal.ofReal (shortSideFactor (min n m)))*
      ((n*m:ℕ)+ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)) := by
  let s := min n m
  have sp : 0<(s:ℝ) := by exact_mod_cast lt_min (NeZero.pos n) (NeZero.pos m)
  have one : (1:ℝ)≤s := by exact_mod_cast lt_min (NeZero.pos n) (NeZero.pos m)
  have lg : 0≤log (2*s) := log_nonneg (by linarith)
  have c0 : 0≤(c:ℝ) := hc.le
  have g : 0≤(s:ℝ)^4*log (2*s) := by positivity
  have factor : 0≤shortSideFactor s := by dsimp [shortSideFactor]; positivity
  have mul_le : (n:ℝ)*m ≤ ((n:ℝ)+m)*s := by
    rcases le_total n m with le|le
    · change _≤_*((min n m:ℕ):ℝ); rw [min_eq_left le]; nlinarith only [sq_nonneg (n:ℝ)]
    · change _≤_*((min n m:ℕ):ℝ); rw [min_eq_right le]; nlinarith only [sq_nonneg (m:ℝ)]
  have scalar : shortSideBase n m c ε ≤ shortSideFactor s*((n:ℝ)*m+(c:ℝ)*((n:ℝ)+m)/ε^2) := by
    have coeff : 0≤(s:ℝ)^3*((c:ℝ)/ε^2)*log (2*s) := by positivity
    have hh := mul_le_mul_of_nonneg_right mul_le coeff
    change (n:ℝ)*m*s*(1+(c:ℝ)/ε^2*(s:ℝ)^2*log (2*s))≤(1+s+(s:ℝ)^4*log (2*s))*_
    have g' := mul_nonneg (show 0≤(n:ℝ)*m by positivity) g
    have p := mul_nonneg (show 0≤(1:ℝ)+s by positivity) (show 0≤(c:ℝ)*((n:ℝ)+m)/ε^2 by positivity)
    ring_nf at hh g' p ⊢
    linarith only [hh,g',p,(show 0≤(n:ℝ)*m by positivity)]
  have eb := ENNReal.ofReal_le_ofReal scalar
  rw [←Nat.cast_mul,ENNReal.ofReal_mul factor,
    ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity),ENNReal.ofReal_natCast] at eb
  exact (short_side_baseline hc he).trans ((mul_le_mul_left' eb 2048).trans_eq (mul_assoc ..).symm)

variable [Nontrivial (Fin n)] [Nontrivial (Fin m)]

/-- One fixed, globally correct rule meets the short-side bound on every
board. It is given the dimensions, tolerance, confidence and noise proxy. -/
theorem short_side_procedure {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    ∃ P : Rule n m,globallyCorrect P c ε δ ∧ ∀ (A : Fin n → Fin m → ℝ) (E : CellLaws A c),
      expected P E ≤ (4096*ENNReal.ofReal confidenceEpisodeFactor)*
        (ENNReal.ofReal (shortSideBase n m c ε)+ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)) := by
  obtain ⟨P,correct,cost⟩ := confidence_procedure (n:=n) (m:=m) hc he hd small
  have b := short_side_baseline (n:=n) (m:=m) hc he
  let F := ENNReal.ofReal (shortSideBase n m c ε)
  let H := ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)
  have u : minimax n m c ε (1/10)+H ≤ 2048*(F+H) := by
    rw [mul_add]; exact add_le_add b (by simpa using mul_le_mul_right' (show (1:ℝ≥0∞)≤2048 by norm_num) H)
  exact ⟨P,correct,fun A E => (cost A E).trans ((mul_le_mul_left' u _).trans_eq (by ring))⟩

/-- The confidence term grows with the sum of the dimensions. The
constant-confidence construction has no logarithm of the longer dimension. -/
theorem short_side_minimax_upper {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    minimax n m c ε δ ≤ (4096*ENNReal.ofReal confidenceEpisodeFactor)*
      (ENNReal.ofReal (shortSideBase n m c ε)+ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)) := by
  obtain ⟨P,correct,cost⟩ := short_side_procedure (n:=n) (m:=m) hc he hd small
  exact (iInf_le _ ⟨P,correct⟩).trans (iSup_le fun A => iSup_le fun E => cost A E)

/-- With the shorter side fixed the upper and lower minimax rates match
up to explicit constants depending only on that side. -/
theorem fixed_short_side_minimax {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    rectangularBenchmark n m c ε δ ≤ (9*ENNReal.ofReal extractionConstant)*minimax n m c ε δ ∧
    minimax n m c ε δ ≤
      (2*ENNReal.ofReal confidenceEpisodeFactor*(2048*ENNReal.ofReal (shortSideFactor (min n m))+1))*rectangularBenchmark n m c ε δ := by
  refine ⟨(worst_pointwise_and_minimax hc he hd small).2.2,?_⟩
  let L := ENNReal.ofReal (log (1/δ))
  let U := ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)
  let K : ℝ≥0∞ := (n*m:ℕ)
  let C := 2048*ENNReal.ofReal (shortSideFactor (min n m))
  have ge : 1≤L := by
    rw [←ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    apply (le_log_iff_exp_le (by positivity : 0<1/δ)).mpr
    exact (le_of_lt exp_one_lt_d9).trans (by apply (le_div_iff₀ hd).mpr; linarith only [small])
  have uu : U≤L*U := by simpa only [one_mul] using mul_le_mul_right' ge U
  have hh : minimax n m c ε (1/10)≤C*(K+L*U) :=
    (fixed_short_side_baseline hc he).trans (mul_le_mul_left' (add_le_add_left uu K) _)
  have all : minimax n m c ε (1/10)+L*U≤(C+1)*(K+L*U) := by
    rw [add_mul,one_mul]; exact add_le_add hh (le_add_self)
  exact (minimax_confidence_upper hc he hd small).trans ((mul_le_mul_left' all _).trans_eq (mul_assoc ..).symm)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
