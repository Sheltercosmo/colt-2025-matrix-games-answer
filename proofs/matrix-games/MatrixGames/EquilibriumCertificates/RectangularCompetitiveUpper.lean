import MatrixGames.EquilibriumCertificates.DiscoveryEpisode
import MatrixGames.EquilibriumCertificates.VariableEpisodeSchedule
import MatrixGames.EquilibriumCertificates.RectangularDiscoverySchedule
import MatrixGames.EquilibriumCertificates.RectangularDiscoveryComparison
import MatrixGames.EquilibriumCertificates.RectangularDiscoveryLower
import MatrixGames.EquilibriumCertificates.PointwiseCertificateTheorem

/-! # A common learner for all rectangular games at high confidence

At epoch j the rule makes 2^j pilot sweeps and spends the same nominal
budget on one shared validation design. The first accepted recommendation
is returned. Both the query schedule and the answer-selection test depend
only on the observations and the advertised experimental parameters. -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RectangularLearning
open MeasureTheory ProbabilityTheory Real Set Finset DiscoveryScale DiscoveryGate VaryingEpisodes
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m] {ε : ℝ} (he : 0<ε) (c : ℝ≥0) (δ : ℝ)

def tolerance (n m : ℕ) (c : ℝ≥0) (δ : ℝ) (j : ℕ) := gate (n*m) (n+m) c (log (1/δ)) j

def sequence : VaryingEpisodes.Sequence n m where
  duration j := DiscoveryEpisode.horizon n m (2^j)
  positive j := by unfold DiscoveryEpisode.horizon DiscoveryEpisode.training; positivity
  policy j := DiscoveryEpisode.policy he (tolerance n m c δ j) (2^j)
  accept j := DiscoveryEpisode.accept (n:=n) (m:=m) he (tolerance n m c δ j) (2^j)
  accept_m j := DiscoveryEpisode.accept_m he _ _
  report j := DiscoveryEpisode.output he (tolerance n m c δ j) (2^j)
  report_m j := DiscoveryEpisode.output_m he _ _

def learner := VaryingEpisodes.rule (sequence (n:=n) (m:=m) he c δ)

private theorem horizons (j : ℕ) : (sequence (n:=n) (m:=m) he c δ).duration j ≤ 3*(n*m)*2^j := by
  change n*m*2^j+(n*m*2^j+Fintype.card (Cell n m))≤_
  rw [show Fintype.card (Cell n m)=n*m by simp [Cell]]
  have b : n*m≤n*m*2^j := Nat.le_mul_of_pos_right _ (by positivity)
  rw [Nat.mul_assoc 3]; omega

def allowance (δ : ℝ) (j : ℕ) := δ/(16*((j:ℝ)+1)*(j+2))

theorem allowances {δ : ℝ} (dp : 0<δ) : (∑' j : ℕ,ENNReal.ofReal (allowance δ j)) ≤ ENNReal.ofReal δ := by
  have part (j : ℕ) : ∑ i∈range j,allowance δ i = δ/16-δ/(16*((j:ℝ)+1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,ih]
      unfold allowance; push_cast
      have a : (j:ℝ)+1≠0 := by positivity
      have b : (j:ℝ)+2≠0 := by positivity
      rw [show (j:ℝ)+1+1=(j:ℝ)+2 by ring]; field_simp; ring
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le; intro j
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by unfold allowance; positivity),part]
  have h : 0≤δ/(16*((j:ℝ)+1)) := by positivity
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable {c δ} (hc : 0<c) (hd : 0<δ)

include hc
omit he in
theorem training_prob (j : ℕ) : ((n:ℝ)*m)*2*exp (-((2^j:ℕ):ℝ)*(tolerance n m c δ j)^2/(128*c)) ≤ 1/16 := by
  have h := pilot_risk (n*m) (n+m) (Nat.mul_pos (NeZero.pos n) (NeZero.pos m))
    (show (0:ℝ)<c from hc) (log (1/δ)) j
  push_cast at h ⊢
  simpa only [tolerance,Nat.cast_mul,mul_comm 2 ((n:ℝ)*m),neg_mul] using h

include hd
omit he in
theorem verification_prob (j : ℕ) :
    ((n:ℝ)+m)*2*exp (-(DiscoveryEpisode.training n m (2^j):ℝ)*(tolerance n m c δ j)^2/(64*c)) ≤ allowance δ j := by
  have h := validation_risk (n*m) (n+m) (Nat.mul_pos (NeZero.pos n) (NeZero.pos m))
    (by have := NeZero.pos n; omega) (show (0:ℝ)<c from hc) hd j
  dsimp only at h
  unfold allowance tolerance DiscoveryEpisode.training; push_cast at h ⊢
  simpa only [Nat.cast_mul,mul_comm 2 ((n:ℝ)+m),neg_mul] using h

theorem episode_error (A : Fin n→Fin m→ℝ) (E : CellLaws A c) (j : ℕ) :
    let S:=sequence (n:=n) (m:=m) he c δ
    law E {ω | let h:=atStage (S.policy j) ω (S.duration j)
      h∈S.accept j ∧ ¬Good A ε (S.report j h).1 (S.report j h).2} ≤ ENNReal.ofReal (allowance δ j) :=
  (DiscoveryEpisode.bad_bound he _ _ (gate_pos (Nat.mul_pos (NeZero.pos n) (NeZero.pos m)) _ hc _ _)
    (pow_pos (by decide) _) hc E).trans (ENNReal.ofReal_le_ofReal (verification_prob hc hd j))

theorem cost_at_cutoff {A : Fin n→Fin m→ℝ} (x : StrictAnswer A ε) (E : CellLaws A c) (small : δ≤1)
    (J : ℕ) (ready : ∀ j≥J,mass x*(2*tolerance n m c δ j)^2≤1) :
    expected (learner he c δ) E ≤ 9*((n*m:ℕ):ℝ≥0∞)*2^J := by
  apply dyadic_cost _ E _ J (horizons he c δ)
  intro j hj
  have risk := DiscoveryEpisode.reject_bound he _ _ x
    (gate_pos (Nat.mul_pos (NeZero.pos n) (NeZero.pos m)) _ hc _ _) (show 0<2^j by positivity)
    (ready j hj) hc E
  refine risk.trans ((add_le_add (ENNReal.ofReal_le_ofReal (training_prob (n:=n) (m:=m) (δ:=δ) hc j))
    (ENNReal.ofReal_le_ofReal (verification_prob hc hd j))).trans ?_)
  have all : allowance δ j≤1/16 := by
    unfold allowance; apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  rw [←ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1/16) (by unfold allowance; positivity)]
  have bound : 1/16+allowance δ j≤1/4 := by linarith
  refine (ENNReal.ofReal_le_ofReal bound).trans_eq ?_
  rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<4),ENNReal.ofReal_ofNat]

theorem error_le (A : Fin n→Fin m→ℝ) (E : CellLaws A c) :
    law E (error (learner he c δ) A ε) ≤ ENNReal.ofReal δ :=
  (error_sum _ E ε _ (episode_error he hc hd A E)).trans (allowances hd)

def High (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) := let L := log (1/δ)
  1024*(max n m:ℕ)*log (2*(n*m:ℕ)) ≤ L ∧
  1024*log (2+log (2+(c:ℝ)/ε^2*(n+m:ℕ)*log (2*(n*m:ℕ)))) ≤ L

theorem cost_named (hn : 2≤n) (hm : 2≤m) (small : δ≤1/10) (high : High n m c ε δ)
    {A : Fin n→Fin m→ℝ} (x : StrictAnswer A ε) (E : CellLaws A c) :
    expected (learner he c δ) E ≤ 294912*(min n m:ℕ)*
      ((footprint x:ℝ≥0∞) + ENNReal.ofReal (log (1/δ))*precision (sqrt c) x) := by
  let L := log (1/δ)
  let s := min n m
  have sp : 0<s := lt_min (NeZero.pos n) (NeZero.pos m)
  have kp : 0<n*m := Nat.mul_pos (NeZero.pos n) (NeZero.pos m)
  have sk : s≤n*m := (min_le_left n m).trans (Nat.le_mul_of_pos_right _ (NeZero.pos m))
  have lp : 0<L := log_pos ((lt_div_iff₀ hd).mpr (by linarith))
  obtain ⟨y,better,cap⟩ := capped_witness he x
  have pos : 0≤mass y := sum_nonneg (fun _ _ => sq_nonneg _)
  have cap' : (c:ℝ)*mass y ≤ 4*((c:ℝ)/ε^2)*(n+m:ℕ) := by
    refine (mul_le_mul_of_nonneg_left cap c.coe_nonneg).trans_eq ?_
    ring
  obtain ⟨large,pilot,dimension,double⟩ := rectangular_cutoff hn hm
    (show 0≤(c:ℝ)/ε^2 by positivity) (mul_nonneg c.coe_nonneg pos) cap' high.1 high.2
  obtain ⟨J,ready,limit⟩ := cutoff kp sp sk (show (0:ℝ)<c from hc) pos large pilot dimension double
  have count' := cost_at_cutoff he hc hd y E (by linarith) J ready
  have kf : ((n*m:ℕ):ℝ)≤s*(footprint x:ℝ) := by exact_mod_cast cells_le_short_side_footprint x
  have stat : 8192*(s:ℝ)*c*mass y*L ≤ 8192*(s:ℝ)*c*mass x*L := by gcongr
  have nnx : 0≤mass x := sum_nonneg (fun _ _ => sq_nonneg _)
  have num : 9*(((n*m:ℕ):ℝ)*2^J) ≤
      294912*(s:ℝ)*((footprint x:ℝ)+L*((c:ℝ)*mass x/4)) := by
    have q : 0≤s*(footprint x:ℝ) := by positivity
    change ((n*m:ℕ):ℝ)*2^J≤2*(n*m:ℕ)+8192*(s:ℝ)*c*mass y*L at limit
    nlinarith only [limit,kf,stat,q]
  have ne := ENNReal.ofReal_le_ofReal num
  rw [ENNReal.ofReal_mul (by norm_num : 0≤(9:ℝ)),ENNReal.ofReal_mul (by positivity : 0≤((n*m:ℕ):ℝ)),
    ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ)),
    ENNReal.ofReal_mul (by positivity : 0≤294912*(s:ℝ)),ENNReal.ofReal_mul (by norm_num : 0≤(294912:ℝ)),
    ENNReal.ofReal_add (by positivity : 0≤(footprint x:ℝ)) (by positivity),
    ENNReal.ofReal_mul lp.le] at ne
  rw [precision_mass,Real.sq_sqrt c.coe_nonneg]
  exact count'.trans (by simpa only [ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat,mul_assoc] using ne)

theorem correct (hn : 2≤n) (hm : 2≤m) (small : δ≤1/10) (high : High n m c ε δ) :
    globallyCorrect (learner (n:=n) (m:=m) he c δ) c ε δ := by
  intro A E
  refine ⟨termination_of_cost _ E ?_,error_le he hc hd A E⟩
  have h := cost_named he hc hd hn hm small high (selectedStrict A he) E
  apply ne_top_of_le_ne_top _ h
  rw [precision_mass]
  finiteness

theorem expected_envelope (hn : 2≤n) (hm : 2≤m) (small : δ≤1/10) (high : High n m c ε δ)
    {A : Fin n→Fin m→ℝ} (E : CellLaws A c) :
    expected (learner he c δ) E ≤ 294912*(min n m:ℕ)*
      certificateEnvelope A ε (sqrt c) (ENNReal.ofReal (log (1/δ))) := by
  unfold certificateEnvelope
  have spos : 0<min n m := lt_min (NeZero.pos n) (NeZero.pos m)
  have nonzero : ((min n m:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast spos.ne'
  rw [ENNReal.mul_iInf_of_ne (mul_ne_zero (by norm_num) nonzero) (by finiteness)]
  exact le_iInf fun x => cost_named he hc hd hn hm small high x E

/-- A single common strategy has competitive ratio of order min(n,m) in
the stated high-confidence range. The ratio compares expected queries
under every admissible cell law to the operational pointwise infimum. -/
theorem rectangular_competitive_upper (hn : 2≤n) (hm : 2≤m) (small : δ≤1/10) (high : High n m c ε δ) :
    globallyCorrect (learner (n:=n) (m:=m) he c δ) c ε δ ∧
    ruleRatio (learner (n:=n) (m:=m) he c δ) c ε δ ≤
      (294912*(min n m:ℕ))*ENNReal.ofReal extractionConstant ∧
    competitive n m c ε δ ≤ (294912*(min n m:ℕ))*ENNReal.ofReal extractionConstant := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have ok := correct he hc hd hn hm small high
  have ratio : ruleRatio (learner (n:=n) (m:=m) he c δ) c ε δ ≤
      (294912*(min n m:ℕ))*ENNReal.ofReal extractionConstant := by
    apply iSup_le; intro A; apply ENNReal.div_le_of_le_mul; apply iSup_le; intro E
    refine (expected_envelope he hc hd hn hm small high E).trans ?_
    exact (mul_le_mul_left' (pointwise_envelope_lower A hc he hd small) _).trans_eq (mul_assoc _ _ _).symm
  exact ⟨ok,ratio,(competitive_le ok).trans ratio⟩

include he in
/-- Matching dimension dependence, with absolute numerical constants. -/
theorem rectangular_competitive_bounds (hn : 2≤n) (hm : 2≤m) (small : δ≤1/10) (high : High n m c ε δ) :
    ENNReal.ofReal ((min n m:ℕ)/200000000 : ℝ) ≤ competitive n m c ε δ ∧
    competitive n m c ε δ ≤ (294912*(min n m:ℕ))*ENNReal.ofReal extractionConstant :=
  ⟨HiddenSearch.competitive_discovery_lower hn hm hc he hd small,
    (rectangular_competitive_upper he hc hd hn hm small high).2.2⟩

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RectangularLearning
