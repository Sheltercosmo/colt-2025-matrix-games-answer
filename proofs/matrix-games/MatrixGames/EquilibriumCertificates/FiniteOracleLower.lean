import MatrixGames.EquilibriumCertificates.FiniteOracleObjective
import MatrixGames.EquilibriumCertificates.PointwiseConfidenceContinuity

/-! # From an admissible finite table to the original pointwise cost -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory Set Behavioral BlockContrast
open scoped NNReal ENNReal
noncomputable section
variable {n m H N k : ℕ} [NeZero n] [NeZero m] {η ξ : ℚ} {W : Finset ℤ}

theorem finite_price_to_pointwise (A : Fin n→Fin m→ℝ) (o : Cell n m→ℝ)
    (ep : 0<η) (xp : 0<ξ) {h r ε α β : ℝ} (rp : 0<r) (Hpos : 0<H) (Npos : 0<N)
    (he : 0<ε) (ap : 0≤α) (bp : 0<β) (kp : 0<k)
    (sweepBudget : 8*(η:ℝ)^2*Real.log (2*n*m/β)≤(k:ℝ)*ε^2) :
    let D := gridEncoder W o h r rp
    let e := (H*n*m:ℕ)*((ξ:ℝ)/(2*r))
    let U := sweepLength n m k
    pointwise A (sqNN (η:ℝ)) ε (α+β+e) ≤ physicalValue D ep xp A ε α U H N+(H+U:ℕ)*ENNReal.ofReal e := by
  let D := gridEncoder W o h r rp
  let e : ℝ := (H*n*m:ℕ)*((ξ:ℝ)/(2*r))
  let U := sweepLength n m k
  have xp' : 0<(ξ:ℝ) := by exact_mod_cast xp
  have ep' : 0<(η:ℝ) := by exact_mod_cast ep
  have hn : 0≤(ξ:ℝ)/(2*r) := by positivity
  have en : 0≤e := by dsimp [e]; positivity
  have eq : (H*n*m:ℕ)*ENNReal.ofReal ((ξ:ℝ)/(2*r))=ENNReal.ofReal e := by
    dsimp [e]; rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  have cp : 0<sqNN (η:ℝ) := by change 0<(η:ℝ)^2; positivity
  change _≤(⨅ T : {T : Public (Cell n m) W n m N H // physicalGood T D ep xp ε α}, physicalPrice T.1 D ep xp A ε U)+_
  rw [ENNReal.iInf_add]; apply le_iInf; intro T
  obtain ⟨P,st,oracle⟩ := oracle_implementation Npos T.1 D k kp
  apply pointwise_le (P:=P)
  · intro B E
    obtain ⟨f,bad,_⟩ := net_transfer T.1 Npos Hpos ep xp E o h r rp ε U
    rw [eq] at bad
    have bound := (oracle B _ E ε).2 β he bp cp sweepBudget
    refine ⟨Filter.Eventually.of_forall fun w => by obtain ⟨j,t⟩ := st w; exact ⟨j,t.1⟩,
      bound.trans ((add_le_add_right (bad.trans (add_le_add_right (ENNReal.ofReal_le_ofReal (T.2 B f)) _)) _).trans_eq ?_)⟩
    rw [ENNReal.ofReal_add (add_nonneg ap bp.le) en,ENNReal.ofReal_add ap bp.le,add_right_comm]
  · intro E
    obtain ⟨f,_,cost⟩ := net_transfer T.1 Npos Hpos ep xp E o h r rp ε U
    rw [eq] at cost
    exact (oracle A _ E ε).1.le.trans (cost.trans (add_le_add_right (le_iSup (fun g : Cell n m→NetMember η ξ => ENNReal.ofReal (observableCost T.1 (channel D (netOracle A ep xp g)) ε U)) f) _))

omit [NeZero n] [NeZero m] in
theorem remove_extra_error (A : Fin n→Fin m→ℝ) (c : ℝ≥0) {ε δ γ : ℝ} (dp : 0<δ) (gp : 0<γ)
    {U : ℕ} (cheap : pointwise A c ε (δ/2)≤U) :
    pointwise A c ε δ ≤ pointwise A c ε (δ+5*γ)+ENNReal.ofReal (10*γ*U/δ) := by
  let t := 5*γ/(δ/2+5*γ)
  have tp : 0<t := by dsimp [t]; positivity
  have tl : t<1 := (div_lt_one (by positivity : 0<δ/2+5*γ)).mpr (by linarith)
  have balance : t*(δ/2)+(1-t)*(δ+5*γ)=δ := by dsimp [t]; field_simp; ring
  have comp := pointwise_interpolate A c ε (ha:=show 0≤δ/2 by positivity) (hb:=show 0≤δ+5*γ by positivity) tp tl
  rw [balance] at comp
  have second : ENNReal.ofReal (1-t) *pointwise A c ε (δ+5*γ)≤pointwise A c ε (δ+5*γ) := by
    calc _ ≤ 1*pointwise A c ε (δ+5*γ) := mul_le_mul_right' (by simpa using ENNReal.ofReal_le_ofReal (show 1-t≤1 by linarith)) _
         _ = _ := one_mul _
  have bound : t≤10*γ/δ := by
    dsimp [t]; apply (div_le_div_iff₀ (by positivity) dp).mpr
    nlinarith [sq_nonneg γ]
  have first : ENNReal.ofReal t*pointwise A c ε (δ/2)≤ENNReal.ofReal (10*γ*U/δ) := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal bound) cheap).trans_eq ?_
    rw [←ENNReal.ofReal_natCast U,←ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  exact comp.trans ((add_le_add first second).trans_eq (add_comm ..))

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
