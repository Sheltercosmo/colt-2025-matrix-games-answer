import MatrixGames.SmallSupportRowScreening
import MatrixGames.FairSignSupportWindow
import MatrixGames.ThinnedLittlewoodOfford

/-! A point concentration bound controls medium and large supports, while
the fixed small-support estimate applies to every nondegenerate entry law. -/
namespace GameUniqueness.AtomicBridge
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal Topology

private theorem medium_of_point (μ : Measure ℝ) [IsProbabilityMeasure μ] (D : ℝ) (hD : 0 < D)
    (hit : ∀ (N : ℕ) (q : Fin N → ℝ), IsStrategy q → ∀ v,
      (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=v} ≤ D/Real.sqrt (((support q).card:ℝ)+1))
    (a : ℝ) (ha : 0<a) : ∃ K : ℕ, ∀ N : ℕ, 0<N →
      (iidColumns μ N).real (denseGap N ((K:ℝ)/N) (a*N/2)) ≤ Real.exp (-(N:ℝ)) := by
  let u := 2*(Real.log 8+1)/a
  let θ := Real.exp (-u)
  have hu : 0<u := by dsimp [u]; positivity
  have sq : Tendsto (fun k : ℕ => Real.sqrt ((k:ℝ)+1)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  obtain ⟨K,hK⟩ := ((tendsto_const_nhds (x := D)).div_atTop sq).eventually_lt_const (Real.exp_pos (-u)) |>.exists
  refine ⟨K,?_⟩
  intro N hn
  have size (q : Fin N → ℝ) (hq : IsStrategy q) (hs : ((K:ℝ)/N)*N≤((support q).card:ℝ)) (v) :
      (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=v}≤θ := by
    rw [div_mul_cancel₀ _ (by exact_mod_cast hn.ne')] at hs
    exact (hit N q hq v).trans ((div_le_div_of_nonneg_left hD.le
      (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)+1)) (Real.sqrt_le_sqrt (by linarith))).trans hK.le)
  have bd := denseGap_cost μ N _ (a*N/2) θ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)) size
  apply bd.trans
  rw [show (8:ℝ)^N = Real.exp ((N:ℝ)*Real.log 8) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
    show θ^⌈a*N/2⌉₊ = Real.exp ((⌈a*N/2⌉₊:ℕ)*(-u)) by rw [Real.exp_nat_mul],
    ←Real.exp_add,Real.exp_le_exp]
  have eq : a*(N:ℝ)/2*u = (Real.log 8+1)*N := by dsimp [u]; field_simp [ha.ne']; ring
  nlinarith [mul_le_mul_of_nonneg_right (Nat.le_ceil (a*N/2)) hu.le]

theorem longGap_of_point (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (non : ∀ x : ℝ, μ.real {x}<1) (D : ℝ) (hD : 0<D)
    (hit : ∀ (N : ℕ) (q : Fin N → ℝ), IsStrategy q → ∀ v,
      (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=v} ≤ D/Real.sqrt (((support q).card:ℝ)+1))
    (a : ℝ) (ha : 0<a) : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (iidColumns μ N).real (longDiscreteGap N a (4*(Real.log 8+1)*N/Real.log N)) ≤ C*Real.exp (-c*N) := by
  obtain ⟨K,middle⟩ := medium_of_point μ D hD hit a ha
  obtain ⟨c,hc,C,hC,small⟩ := general_smallLong μ non a ha K
  refine ⟨min c 1,lt_min hc zero_lt_one,C+2,by positivity,?_⟩
  filter_upwards [small,denseGap_log_of_point μ D hit (a/2) (half_pos ha),eventually_ge_atTop 1] with N hs hd hn
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := ⟨by simp [P,iidColumns,Measure.pi_univ]⟩
  let g := 4*(Real.log 8+1)*N/Real.log N
  have sub : longDiscreteGap N a g ⊆ smallLong N K a ∪ denseGap N ((K:ℝ)/N) (a*N/2) ∪ denseGap N (a/2) g := by
    rintro A ⟨v,p,q,hp,hq,ht,hg⟩
    by_cases sm : (support q).card ≤ K
    · exact Or.inl (Or.inl ⟨v,p,q,hp,hq,sm,ht⟩)
    by_cases big : (a/2)*(N:ℝ) ≤ ((support q).card:ℝ)
    · exact Or.inr ⟨v,p,q,hp,hq,big,hg⟩
    refine Or.inl (Or.inr ⟨v,p,q,hp,hq,?_,?_⟩)
    · rw [div_mul_cancel₀ _ (by positivity : (N:ℝ)≠0)]
      exact_mod_cast (Nat.le_of_not_ge sm)
    · have sz : (support q).card ≤ (tightRows A v q).card := by
        exact_mod_cast (show ((support q).card:ℝ) ≤ ((tightRows A v q).card:ℝ) by
          linarith [mul_nonneg ha.le (Nat.cast_nonneg N)])
      rw [Nat.cast_sub sz]
      linarith
  have prob := (measureReal_mono (μ := P) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_union_le _ _) _))
  have one : Real.exp (-(N:ℝ)) ≤ Real.exp (-(min c 1)*N) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right (min_le_right c 1) (Nat.cast_nonneg N)]
  have early : Real.exp (-c*N) ≤ Real.exp (-(min c 1)*N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _))
  apply (prob.trans (add_le_add (add_le_add (hs.trans (mul_le_mul_of_nonneg_left early hC.le))
    ((middle N hn).trans one)) (hd.trans one))).trans_eq
  ring

/-- A symmetric nondegenerate law has exponentially few optimal vertices with
a linear number of tight rows and an excess of order N / log N. -/
theorem general_longGap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0)
    (a : ℝ) (ha : 0<a) : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (iidColumns μ N).real (longDiscreteGap N a (4*(Real.log 8+1)*N/Real.log N)) ≤ C*Real.exp (-c*N) := by
  obtain ⟨ceiling,atoms⟩ := RectangularDefect.symmetric_atom_ceiling μ sym nonzero
  have non (x : ℝ) : μ.real {x}<1 := by
    simpa only [measureReal_def,ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ {x}) ENNReal.one_ne_top).mpr ((atoms x).trans_lt ceiling)
  obtain ⟨D,hD,hit⟩ := general_strategy_sperner μ sym (non 0)
  exact longGap_of_point μ non D hD hit a ha

/-- Simultaneously for all optimal strategies of both players, support sizes
concentrate at half the dimension. The entire interval of support sizes has
width O(N / log N), with an exponentially small exception probability.
The result allows arbitrary atoms, infinite support and infinite variance. -/
theorem general_support_window (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0)
    (ε : ℝ) (he : 0<ε) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, let N := n+1
      (Measure.pi (fun _ : Fin N × Fin N => μ)).real
        {z | SupportRange.smallest z + 2*discreteGapBound N < SupportRange.largest z ∨
          (SupportRange.smallest z:ℝ) < (1/2-ε)*N ∨ (1/2+ε)*N < (SupportRange.largest z:ℝ)} ≤
          C*Real.exp (-c*N) :=
  support_window_of_longGap μ sym (general_longGap μ sym nonzero _ (by norm_num)) ε he

end GameUniqueness.AtomicBridge
