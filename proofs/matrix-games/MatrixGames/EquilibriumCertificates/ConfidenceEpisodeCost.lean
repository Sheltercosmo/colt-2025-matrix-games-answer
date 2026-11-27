import MatrixGames.EquilibriumCertificates.ValidationEpisode
import MatrixGames.EquilibriumCertificates.MinimaxConfidenceDecomposition

/-! # Choosing an episode within the minimax baseline and the confidence budget -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
open MeasureTheory ProbabilityTheory Real Set Function Knockout
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] [Nontrivial (Fin n)] [Nontrivial (Fin m)]

def confidenceEpisodeFactor : ℝ := 134220000+1017*extractionConstant

theorem confidenceEpisodeFactor_pos : 0<confidenceEpisodeFactor := by
  unfold confidenceEpisodeFactor; linarith [extractionConstant_pos]

/-- A single bounded search and validation episode, including uniform
probability bounds on its observed acceptance event and terminal report. -/
structure ConfidenceEpisode (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) where
  horizon : ℕ
  positive : 0<horizon
  policy : Rule n m
  accepted : Set Past
  measurable_accepted : MeasurableSet accepted
  output : Past → Answer n m
  measurable_output : Measurable output
  risk : ∀ (A : Fin n → Fin m → ℝ) (E : CellLaws A c),
    let h := fun ω => atStage policy ω horizon
    1/2 ≤ (law E).real {ω | h ω ∈ accepted} ∧
      (law E).real {ω | h ω ∈ accepted ∧ ¬Good A ε (output (h ω)).1 (output (h ω)).2} ≤ δ/2

omit [Nontrivial (Fin n)] [Nontrivial (Fin m)] in
theorem minimax_ne_top_of_sweep {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ) :
    minimax n m c ε δ≠∞ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8*(c:ℝ)*log (2*n*m/δ)/ε^2)
  have budget : 8*(c:ℝ)*log (2*n*m/δ)≤((k+1:ℕ):ℝ)*ε^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos he)).mp
    exact hk.le.trans (by push_cast; linarith)
  have ok := sweep_global (n:=n) (m:=m) (Nat.zero_lt_succ k) he hd hc budget
  have bound : minimax n m c ε δ ≤ ((n*m*(k+1):ℕ):ℝ≥0∞) :=
    (iInf_le _ ⟨sweep (k+1),ok⟩).trans (iSup_le fun _ => iSup_le fun E => (sweep_expected E _).le)
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) bound

theorem exists_confidence_episode {ε δ : ℝ} {c : ℝ≥0} (hc : 0<c) (he : 0<ε) (hd : 0<δ)
    (small : δ≤1/10) :
    ∃ T : ConfidenceEpisode n m c ε δ, (T.horizon:ℝ≥0∞)≤ ENNReal.ofReal confidenceEpisodeFactor*
      (minimax n m c ε (1/10)+ENNReal.ofReal (log (1/δ))*ENNReal.ofReal ((c:ℝ)*((n:ℝ)+m)/ε^2)) := by
  classical
  have finite := minimax_ne_top_of_sweep (n:=n) (m:=m) hc he (by norm_num : (0:ℝ)<1/10)
  let M := minimax n m c ε (1/10)
  let B := M.toReal
  let d := log (1/δ)
  let U := (c:ℝ)*((n:ℝ)+m)/ε^2
  have bn : 0≤B := ENNReal.toReal_nonneg
  have mb : ENNReal.ofReal B=M := ENNReal.ofReal_toReal finite
  have lg : 0<d := Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))
  have up : 0≤U := by dsimp [U]; positivity
  have near : M < ENNReal.ofReal (B+1) := by rw [←mb]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  let K := (⨅ P : {P : Rule n m // globallyCorrect P c (ε/8) (1/10)},
    ⨆ (A : Fin n → Fin m → ℝ) (E : CellLaws A c),expected P.1 E)
  have tol : K≤64*M := by
    simpa only [show 8*(ε/8)=ε by ring] using AmplifiedOracle.minimax_tolerance_amplification n m c (ε/8) (1/10)
  have near' : K < ENNReal.ofReal (100*(B+1)) := by
    have bound : M ≤ ENNReal.ofReal (B+1) := near.le
    refine tol.trans_lt ((mul_le_mul_left' bound 64).trans_lt ?_)
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤100)]
    apply (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (by linarith : 0<B+1)).ne' ENNReal.ofReal_ne_top).mpr
    norm_num
  obtain ⟨P,price⟩ := iInf_lt_iff.mp near'
  let H := ⌈1000*(B+1)⌉₊
  have lh : 1000*(B+1) ≤ (H:ℝ) := Nat.le_ceil _
  have uh : (H:ℝ)≤1000*(B+1)+1 := (Nat.ceil_lt_add_one (by linarith : (0:ℝ)≤1000*(B+1))).le
  have hpos : 0<H := by exact_mod_cast (show (0:ℝ)<H by linarith)
  have cheap (A : Fin n → Fin m → ℝ) (E : CellLaws A c) : expected P.1 E<ENNReal.ofReal ((H:ℝ)/10) :=
    ((le_iSup (fun E : CellLaws A c => expected P.1 E) E).trans
      (le_iSup (fun A => ⨆ E : CellLaws A c,expected P.1 E) A)).trans_lt
        (price.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  let X := proposed P.val H
  let L := 2*d
  let S := endTime X ε c L
  have so : H≤S :=
    (roundStart_mono _ _ _ (show 0≤rounds n+1 from Nat.zero_le _)).trans
      (roundStart_mono _ _ _ (show 0≤rounds m+1 from Nat.zero_le _))
  refine ⟨⟨S,hpos.trans_le so,validationRule X ε c L P.val,accept X ε c L,measurable_accept _ _ _ _,
    episodeReport X,measurable_episodeReport X,episode_performance P.val H hc he hd small P.property cheap⟩,?_⟩
  change (S:ℝ≥0∞) ≤ ENNReal.ofReal confidenceEpisodeFactor*(M+ENNReal.ofReal d*ENNReal.ofReal U)
  have cov : ((n*m:ℕ):ℝ≥0∞) ≤ ENNReal.ofReal extractionConstant*M :=
    (worst_coverage (n:=n) (m:=m) hc he (by norm_num : (0:ℝ)<1/10) le_rfl).trans
      (mul_le_mul_left' (iSup_le (fun A => pointwise_le_minimax A c ε (1/10))) _)
  have cov' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite) cov
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal extractionConstant_pos.le] at cov'
  push_cast at cov'
  change (n:ℝ)*m≤extractionConstant*B at cov'
  have nm : (1:ℝ)≤(n:ℝ)*m := by exact_mod_cast Nat.mul_pos (NeZero.pos n) (NeZero.pos m)
  have sb := endTime_budget X he (by exact_mod_cast hc : 0<(c:ℝ)) (show 0<L by dsimp [L]; positivity)
  change (S:ℝ)≤H+16*(n:ℝ)*m+67108864*((n:ℝ)+m)*c*(2*d)/ε^2 at sb
  have ss : 67108864*((n:ℝ)+m)*c*(2*d)/ε^2=134217728*d*U := by dsimp [U]; ring
  rw [ss] at sb
  have upper : (S:ℝ)≤confidenceEpisodeFactor*(B+d*U) := by
    have pos := mul_nonneg lg.le up
    have plus := mul_nonneg extractionConstant_pos.le pos
    dsimp [confidenceEpisodeFactor]
    nlinarith only [sb,uh,bn,nm,cov',pos,plus]
  simpa only [ENNReal.ofReal_natCast,ENNReal.ofReal_mul confidenceEpisodeFactor_pos.le,
    ENNReal.ofReal_add bn (mul_nonneg lg.le up),mb,ENNReal.ofReal_mul lg.le] using ENNReal.ofReal_le_ofReal upper

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment
