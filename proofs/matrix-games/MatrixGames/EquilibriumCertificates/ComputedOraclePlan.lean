import MatrixGames.EquilibriumCertificates.FiniteOracleBudgets
import MatrixGames.EquilibriumCertificates.ComputableLotterySize

/-! # A computable finite experiment for a prescribed accuracy -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.OracleBudget
open Real ReportLottery

structure Plan where
  γ : ℚ
  q : ℚ
  r : ℚ
  h : ℚ
  ξ : ℚ
  backup : ℕ
  horizon : ℕ
  cutoff : ℕ
  windowBins : ℕ
  reports : ℕ
  cheapReps : ℕ
  deriving Repr

def compute (n m : ℕ) (η ε δ e : ℚ) : Plan :=
  let k₀ := reps n m η ε (δ/2)
  let B := sweepLength n m k₀
  let γ := margin δ e B
  let q := capRatio e B
  let k := reps n m η ε γ
  let U := sweepLength n m k
  let t := deadline U q
  let H := t+U+1
  let K := H*n*m
  let tol := resolution γ e (H+U)
  let r := smoothWidth η tol K
  let h := binWidth r tol K
  ⟨γ,q,r,h,noiseTolerance r tol K,k,H,t,radiusBins η r h e U K,rationalSize n m γ,k₀⟩

structure Certified (n m : ℕ) (η ε δ e : ℚ) (g : Plan) : Prop where
  γpos : 0<g.γ
  qpos : 0<g.q
  rpos : 0<g.r
  small : g.r<η
  hpos : 0<g.h
  ξpos : 0<g.ξ
  horizon_eq : g.horizon=g.cutoff+sweepLength n m g.backup+1
  enough_reports : enough n m g.reports (g.γ:ℝ)
  reports_pos : 0<g.reports
  backup_pos : 0<g.backup
  cheap_pos : 0<g.cheapReps
  backup_budget : 8*(η:ℝ)^2*log (2*n*m/(g.γ:ℝ))≤(g.backup:ℝ)*(ε:ℝ)^2
  cheap_budget : 8*(η:ℝ)^2*log (2*n*m/((δ:ℝ)/2))≤(g.cheapReps:ℝ)*(ε:ℝ)^2
  cap_budget : (sweepLength n m g.backup:ℚ)≤g.q*g.cutoff
  cap_price : g.q*sweepLength n m g.cheapReps≤e
  mix_price : 10*g.γ*sweepLength n m g.cheapReps/δ≤e
  risk_mesh : ((g.horizon*n*m:ℕ):ℚ)*(g.h/g.r+g.r/(2*η))≤g.γ
  price_mesh : (g.horizon:ℚ)*(((g.horizon*n*m:ℕ):ℚ)*(g.h/g.r+g.r/(2*η)))≤e
  risk_noise : ((g.horizon*n*m:ℕ):ℚ)*(g.ξ/(2*g.r))≤g.γ
  price_noise : ((g.horizon+sweepLength n m g.backup:ℕ):ℚ)*(((g.horizon*n*m:ℕ):ℚ)*(g.ξ/(2*g.r)))≤e
  overflow : (sweepLength n m g.backup:ℝ)*(g.horizon*n*m:ℕ)*
    (2*exp (-((g.windowBins:ℝ)*(g.h:ℝ))^2/(2*((η:ℝ)^2+(g.r:ℝ)^2))))≤(e:ℝ)

theorem compute_certified (n m : ℕ) {η ε δ e : ℚ} (yp : 0<η) (ep : 0<ε) (dp : 0<δ) (acc : 0<e) :
    Certified n m η ε δ e (compute n m η ε δ e) := by
  let k₀ := reps n m η ε (δ/2)
  let B := sweepLength n m k₀
  let γ := margin δ e B
  let q := capRatio e B
  let k := reps n m η ε γ
  let U := sweepLength n m k
  let t := deadline U q
  let H := t+U+1
  let K := H*n*m
  let tol := resolution γ e (H+U)
  let r := smoothWidth η tol K
  let h := binWidth r tol K
  have ⟨gp,mix⟩ := margin_spec dp acc B
  have ⟨qp,cap,bud⟩ := cap_spec acc B U
  have a := resolution_spec acc gp (H+U)
  have f := mesh_spec yp a.1 K
  have c := reps_spec n m (η:=η) ep (half_pos dp)
  have b := reps_spec n m (η:=η) ep gp
  refine ⟨gp,qp,f.1,f.2.1,f.2.2.1,f.2.2.2.1,rfl,enough_rationalSize n m gp,?_,
    b.1,c.1,b.2,?_,bud,cap,mix,f.2.2.2.2.1.trans a.2.1,?_,f.2.2.2.2.2.trans a.2.1,?_,?_⟩
  · exact Nat.zero_lt_of_lt (Nat.zero_lt_one.trans_le (le_max_left _ _))
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using c.2
  · refine le_trans (mul_le_mul_of_nonneg_left f.2.2.2.2.1 (Nat.cast_nonneg H)) ?_
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right H U)) a.1.le).trans a.2.2
  · exact (mul_le_mul_of_nonneg_left f.2.2.2.2.2 (Nat.cast_nonneg (H+U))).trans a.2.2
  · exact window_spec acc f.2.2.1 yp U K

end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.OracleBudget
