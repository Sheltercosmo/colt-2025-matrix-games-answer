import MatrixGames.EquilibriumCertificates.FiniteWindowProbabilities
import MatrixGames.EquilibriumCertificates.LatticeSamplingLaw

/-! # Unbounded lattice observations at finite-noise environments

There is no overflow symbol in this channel. At each particular real board,
the enumerated noise law and the bounded jitter give finite support on the
integer lattice. The support may translate arbitrarily far as the board
varies. The same noise assignment works for every lattice origin.
-/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
open MeasureTheory ProbabilityTheory Set UniformSmoothing ObservationBins NoiseNet NoiseTables
open scoped BigOperators NNReal ENNReal
noncomputable section
variable {n m : ℕ} {A : Fin n→Fin m→ℝ}

def integerEncoder (o : Cell n m→ℝ) (h r : ℝ) (rp : 0<r) : RandomizedEncoder n m (Option ℤ) where
  symbol a z := some (index (o a) h (z.1+jitterDraw r rp z.2))
  measurable_symbol _ := (measurable_of_countable (some : ℤ→Option ℤ)).comp
    ((index_measurable _ _).comp (measurable_fst.add ((jitterDraw_law r rp).measurable.comp measurable_snd)))

def binLaw (μ : Measure ℝ) (o h r : ℝ) := (smoothedLaw μ id r).map (index o h)

theorem integer_encoder_law {c : ℝ≥0} (o : Cell n m→ℝ) (h r : ℝ) (rp : 0<r)
    (E : CellLaws A c) (a : Cell n m) : symbolLaw (integerEncoder o h r rp) E a =
      (binLaw (E.marginal a) (o a) h r).map some := by
  letI := E.probability a
  letI := jitter_probability rp
  have noise := (MeasurePreserving.id (E.marginal a)).prod (jitterDraw_law r rp)
  have shift : MeasurePreserving (fun z : ℝ×ℝ => z.1+z.2) ((E.marginal a).prod (jitter r))
      (smoothedLaw (E.marginal a) id r) := ⟨measurable_fst.add measurable_snd,rfl⟩
  have mi := index_measurable (o a) h
  have ms := measurable_of_countable (some : ℤ→Option ℤ)
  rw [binLaw,Measure.map_map ms mi,←(shift.comp noise).map_eq,Measure.map_map (ms.comp mi) (shift.comp noise).measurable]
  rfl

theorem unbounded_net_assignment {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) (E : CellLaws A (BlockContrast.sqNN (η:ℝ))) :
    ∃ d : Cell n m→NetMember η ξ, ∀ (o : Cell n m→ℝ) (h r : ℝ) (rp : 0<r) (a : Cell n m),
      let F := netOracle A ep xp d
      let enc := integerEncoder o h r rp
      TestBound (symbolLaw enc E a) (symbolLaw enc F a) (ENNReal.ofReal ((ξ:ℝ)/(2*r))) ∧
      TestBound (symbolLaw enc F a) (symbolLaw enc E a) (ENNReal.ofReal ((ξ:ℝ)/(2*r))) := by
  have cell (a : Cell n m) := @cell_fit (E.marginal a) (E.probability a) η ξ ep xp (A a.1 a.2) (E.mean a) (E.proxy a)
  choose d hd using cell
  refine ⟨d,fun o h r rp a => ?_⟩
  dsimp only
  rw [integer_encoder_law,integer_encoder_law]
  have push {P Q : Measure ℝ} (b : TestBound P Q (ENNReal.ofReal ((ξ:ℝ)/(2*r)))) :=
    push_test (push_test b (index_measurable (o a) h)) (measurable_of_countable (some : ℤ→Option ℤ))
  exact ⟨push (hd a r rp).1,push (hd a r rp).2⟩

def possibleBins (m B o h r : ℝ) : Finset ℤ := Finset.Icc (index o h (m-B-r)) (index o h (m+B+r))

private theorem outside_bin {B h r : ℝ} (hp : 0<h) {x : ℝ} (bd : |x|≤B)
    (m o : ℝ) {j : ℤ} (outside : j∉possibleBins m B o h r) :
    fraction (edge o h j) (edge o h (j+1)) (m+x) r=0 := by
  rw [fraction,max_eq_right,zero_div]
  apply sub_nonpos.mpr
  by_cases low : j < index o h (m-B-r)
  · have hfloor := (le_div_iff₀ hp).mp (Int.floor_le ((m-B-r-o)/h))
    have ord : (j+1:ℤ) ≤ index o h (m-B-r) := by omega
    have rc : ((j+1:ℤ):ℝ)≤(index o h (m-B-r):ℤ) := by exact_mod_cast ord
    have edgeBound : edge o h (j+1)≤m-B-r := by
      unfold edge; change (index o h (m-B-r):ℝ)*h≤m-B-r-o at hfloor
      linarith only [hfloor,mul_le_mul_of_nonneg_right rc hp.le]
    exact (min_le_left ..).trans ((edgeBound.trans (by linarith [(abs_le.mp bd).1])).trans (le_max_right ..))
  · have high : index o h (m+B+r)<j := by
      by_contra! hj
      exact outside (Finset.mem_Icc.mpr ⟨le_of_not_gt low,hj⟩)
    have hfloor := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((m+B+r-o)/h))
    have rc : (((index o h (m+B+r):ℤ):ℝ)+1)≤(j:ℝ) := by exact_mod_cast (show index o h (m+B+r)+1≤j by omega)
    have edgeBound : m+B+r≤edge o h j := by
      unfold edge; change m+B+r-o<((index o h (m+B+r):ℝ)+1)*h at hfloor
      linarith only [hfloor,mul_le_mul_of_nonneg_right rc hp.le]
    exact (min_le_right ..).trans (((by linarith [(abs_le.mp bd).2] : m+x+r≤m+B+r).trans edgeBound).trans (le_max_left ..))

private theorem output_bounded {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) (d : NetMember η ξ) (i : Labels η ξ) :
    |(output d.1 η i:ℝ)|≤(radius η ξ:ℝ)+(roundingStep η ξ:ℝ) := by
  have rp : 0<clipRadius η ξ := by unfold clipRadius; positivity
  have bp : 0<radius η ξ := by unfold radius; positivity
  have hp : 0<roundingStep η ξ := by unfold roundingStep; positivity
  have b := (Finset.mem_filter.mp d.property).2.2.1 i
  have k := factor_bounds ep hp
  have b' : |output d.1 η i|≤radius η ξ+roundingStep η ξ := by
    rw [output,abs_mul,abs_of_nonneg k.1.le]
    exact ((mul_le_mul_of_nonneg_right k.2 (abs_nonneg _)).trans_eq (one_mul _)).trans b
  exact_mod_cast b'

theorem net_bin_measure {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) (d : Cell n m→NetMember η ξ)
    (o : Cell n m→ℝ) {h r : ℝ} (hp : 0<h) (rp : 0<r) (a : Cell n m) (j : ℤ) :
    (binLaw ((netOracle A ep xp d).marginal a) (o a) h r).real {j}=
      netFraction (d a) (A a.1 a.2) (o a) h r j := by
  rw [binLaw,net_smoothing ep xp d a rp]
  have full := (Finset.mem_filter.mp (d a).property).2.1
  exact atomic_symbol_probability _ _ (fun i => by unfold mass; positivity) full _ _ hp rp j

private theorem sum_atoms (Q : Measure ℤ) (S : Finset ℤ) (off : ∀ j,j∉S → Q {j}=0) :
    (∑ y∈S, Q {y} • Measure.dirac y)=Q := by
  apply Measure.ext_of_singleton
  intro j
  simp only [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply,Set.mem_singleton_iff,Pi.one_apply,mul_ite,mul_one,mul_zero]
  by_cases hj : j∈S <;> simp [hj,off]

def latticeGame {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) (A : Fin n→Fin m→ℝ)
    (d : Cell n m→NetMember η ξ) (o : Cell n m→ℝ) {h r : ℝ} (hp : 0<h) (rp : 0<r) : BinnedGame n m := by
  let B := (radius η ξ:ℝ)+(roundingStep η ξ:ℝ)
  let S (a : Cell n m) := possibleBins (A a.1 a.2) B (o a) h r
  let Q (a : Cell n m) := binLaw ((netOracle A ep xp d).marginal a) (o a) h r
  have prob (a : Cell n m) : IsProbabilityMeasure (Q a) := by
    letI := (netOracle A ep xp d).probability a
    letI := smoothed_probability (μ:=(netOracle A ep xp d).marginal a) measurable_id rp
    exact isProbabilityMeasure_map (index_measurable (o a) h).aemeasurable
  letI := prob
  have off (a : Cell n m) (j : ℤ) (hj : j∉S a) : Q a {j}=0 := by
    have p := net_bin_measure (A:=A) ep xp d o hp rp a j
    have z : netFraction (d a) (A a.1 a.2) (o a) h r j=0 := by
      unfold netFraction
      apply Finset.sum_eq_zero
      intro i _
      rw [outside_bin hp (output_bounded ep xp (d a) i) (A a.1 a.2) (o a) hj,mul_zero]
    change (Q a).real {j}=_ at p
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (p.trans z)
  refine ⟨A,S,fun a j => (Q a {j}).toNNReal,?_,?_⟩
  · intro a
    apply NNReal.eq
    push_cast
    have mass := congrArg (fun M : Measure ℤ => M Set.univ) (sum_atoms (Q a) (S a) (off a))
    simp only [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at mass
    have real := congrArg ENNReal.toReal mass
    simpa only [ENNReal.toReal_sum (fun i _ => measure_ne_top (Q a) _),ENNReal.toReal_one] using real
  · intro a j hj
    change (Q a {j}).toNNReal=0
    rw [off a j hj]; rfl

@[simp] theorem latticeGame_board {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) (A : Fin n→Fin m→ℝ)
    (d : Cell n m→NetMember η ξ) (o : Cell n m→ℝ) {h r : ℝ} (hp : 0<h) (rp : 0<r) :
    (latticeGame ep xp A d o hp rp).board=A := rfl

theorem latticeGame_law {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) (A : Fin n→Fin m→ℝ)
    (d : Cell n m→NetMember η ξ) (o : Cell n m→ℝ) {h r : ℝ} (hp : 0<h) (rp : 0<r)
    (ε : ℝ) (a : Cell n m) :
    symbolLaw (integerEncoder o h r rp) (netOracle A ep xp d) a =
      (integerLaw ((latticeGame ep xp A d o hp rp).experiment ε) a).map some := by
  rw [integer_encoder_law]
  congr 1
  let G := latticeGame ep xp A d o hp rp
  let Q := binLaw ((netOracle A ep xp d).marginal a) (o a) h r
  letI := (netOracle A ep xp d).probability a
  letI := smoothed_probability (μ:=(netOracle A ep xp d).marginal a) measurable_id rp
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_map (index_measurable (o a) h).aemeasurable
  have w (j : ℤ) : (G.prob a j:ℝ≥0∞)=Q {j} := ENNReal.coe_toNNReal (measure_ne_top Q {j})
  have zero (j : ℤ) (hj : j∉G.bins a) : Q {j}=0 := by rw [←w,G.outside a j hj]; rfl
  change Q = ∑ y∈G.bins a, (G.prob a y:ℝ≥0∞) • Measure.dirac y
  simp only [w]
  exact (sum_atoms Q _ zero).symm

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.FiniteChannel
