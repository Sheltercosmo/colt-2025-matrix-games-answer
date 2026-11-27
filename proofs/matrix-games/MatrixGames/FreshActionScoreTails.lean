import MatrixGames.MixedLawUniquenessAndScores
import MatrixGames.SupportConcentration

/-! Uniform tail control for the actual fresh-action score difference. -/
namespace GameUniqueness.ScoreTails
open MeasureTheory Filter Set ActualDeletion ActualSupport Selector SupportConcentration
  PoissonBridge ScoreInversion AtomicBridge
open scoped ENNReal Topology

theorem abs_diff (μ : Measure ℝ) {N : ℕ} (hn : 0<N) (z : Flat N N) :
    |diffScore μ z| = Real.sqrt N*|(passF μ z:ℝ)-(passG μ z:ℝ)| :=
  coordinate_distance hn _ _

theorem abs_diff_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ}
    (hn : 0<N) (z : Flat N N) : |diffScore μ z| ≤ Real.sqrt N := by
  have hf : (passF μ z:ℝ) ≤ 1 := by exact_mod_cast F_le_one (Measure.pi fun _ : Fin N => μ) (readBoard z)
  have hg : (passG μ z:ℝ) ≤ 1 := by exact_mod_cast G_le_one (Measure.pi fun _ : Fin N => μ) (readBoard z)
  rw [abs_diff μ hn]
  apply (mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  exact abs_le.mpr ⟨by linarith [(passF μ z).coe_nonneg],by linarith [(passG μ z).coe_nonneg]⟩

theorem diffuse_diff_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (N : ℕ) (hn : 0<N) (t : ℝ) (ht : 0<t) :
    (law μ N N).real {z | t < |diffScore μ z|} ≤ 4*Real.exp (1/4-t^2/64) := by
  by_cases hb : t < Real.sqrt N
  · let s := Real.sqrt (N:ℝ)
    have hs : 0<s := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hs2 : s^2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
    let h := t/(2*s)
    have hh : 0 < h := div_pos ht (by positivity)
    have h1 : h ≤ 1 := (div_le_one (by positivity)).mpr (by change t ≤ 2*Real.sqrt N; linarith [Real.sqrt_nonneg (N:ℝ)])
    let E := {z : Flat N N | h ≤ |Q z-(passF μ z:ℝ)|}
    let G := {z : Flat N N | h ≤ |Q z-(passG μ z:ℝ)|}
    have cover : {z : Flat N N | t < |diffScore μ z|} ⊆ E ∪ G := by
      intro z hz
      by_contra! bad
      have f : |Q z-(passF μ z:ℝ)| < h := lt_of_not_ge fun u => bad (Or.inl u)
      have g : |Q z-(passG μ z:ℝ)| < h := lt_of_not_ge fun u => bad (Or.inr u)
      have v : |(passF μ z:ℝ)-(passG μ z:ℝ)| < h+h := by
        have tv := abs_sub_le (passF μ z:ℝ) (Q z) (passG μ z:ℝ)
        have f' : |(passF μ z:ℝ)-Q z| < h := by rwa [abs_sub_comm]
        exact tv.trans_lt (add_lt_add f' g)
      have u := mul_lt_mul_of_pos_left v hs
      have id : s*(h+h) = t := by dsimp [h]; field_simp; ring
      rw [id] at u
      exact (not_lt.mpr u.le) ((abs_diff μ hn z) ▸ hz)
    have eqn : (N:ℝ)*h^2/16 = t^2/64 := by rw [←hs2]; dsimp only [h]; field_simp; ring
    have base := (measureReal_mono (μ := law μ N N) cover).trans ((measureReal_union_le _ _).trans
      (add_le_add (iid_F_concentration μ N N hn hn h hh h1) (iid_G_concentration μ sym N N hn hn h hh h1)))
    rw [eqn] at base
    linarith only [base]
  · have h : {z : Flat N N | t < |diffScore μ z|} = ∅ := eq_empty_iff_forall_not_mem.mpr
      (fun z => not_lt.mpr ((abs_diff_bound μ hn z).trans (le_of_not_gt hb)))
    rw [h,measureReal_empty]; positivity

private theorem diff_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) : Measurable (diffScore μ (n := N)) :=
  (scoreMap_meas μ N).fst.sub (scoreMap_meas μ N).snd

/-- Thresholds are uniform in t. The exponential term in n is the cost of
transferring from a smoothed board to the same-size actual board. -/
theorem mixed_diff_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hd : (atomMass μ).toReal < 1) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0<t →
      (law μ (n+1) (n+1)).real {z | t+2 < |diffScore μ z|} ≤
        C*Real.exp (-c*(n+1)) + 4*Real.exp (1/4-t^2/64) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show (atomMass μ).toReal/2 < 1/2 by linarith)
  let e := a*(1-(atomMass μ).toReal)
  have he : 0<e := mul_pos ((div_nonneg ENNReal.toReal_nonneg zero_le_two).trans_lt ha) (sub_pos.mpr hd)
  obtain ⟨b,hb,B,hB,strong⟩ := MixedGeneral.exponential_strong μ sym a ha ha'
  refine ⟨min b e,lt_min hb he,B+1,by positivity,?_⟩
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have small : Tendsto (fun n : ℕ => 2*Real.sqrt (n+1:ℕ)*Real.exp (-e*(n+1:ℕ))) atTop (𝓝 0) := by
    have H := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) e he).comp grow).const_mul 2
    simpa [Real.sqrt_eq_rpow,Function.comp_def,mul_assoc] using H
  filter_upwards [small.eventually_lt_const zero_lt_one] with n hs
  intro t ht
  let N := n+1
  let P := cellCoupling μ (Fin N × Fin N)
  obtain ⟨k,hk⟩ := board_coupled μ n (a := a) hd
  let ν := smoothLaw μ k
  let x := fun w => scoreMap μ N (baseDraw w)
  let y := fun w => scoreMap ν N (smoothDraw k w)
  let E := {w | 2*Real.sqrt N*Real.exp (-e*N) < dist (y w) (x w)}
  have cover : baseDraw ⁻¹' {z : Flat N N | t+2 < |diffScore μ z|} ⊆
      E ∪ smoothDraw k ⁻¹' {z : Flat N N | t < |diffScore ν z|} := by
    intro w hw
    by_cases de : w ∈ E
    · exact Or.inl de
    right
    have d : dist (y w) (x w) ≤ 1 := (le_of_not_gt de).trans hs.le
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at d
    change t+2 < |(x w).1-(x w).2| at hw
    change t < |(y w).1-(y w).2|
    apply lt_of_not_ge
    intro H
    obtain ⟨u,v⟩ := abs_le.mp H
    obtain ⟨i,j⟩ := abs_le.mp d.1
    obtain ⟨i',j'⟩ := abs_le.mp d.2
    exact (not_le.mpr hw) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have eql := (baseDraw_preserving (I := Fin N × Fin N) μ).measure_preimage
    (s := {z : Flat N N | t+2 < |diffScore μ z|})
    (measurableSet_lt measurable_const (diff_meas μ N).abs).nullMeasurableSet
  have eqr := (smoothDraw_preserving (I := Fin N × Fin N) μ k).measure_preimage
    (s := {z : Flat N N | t < |diffScore ν z|})
    (measurableSet_lt measurable_const (diff_meas ν N).abs).nullMeasurableSet
  have un := (measureReal_mono (μ := P) cover).trans (measureReal_union_le _ _)
  unfold Measure.real at un
  rw [eql,eqr] at un
  have tail := diffuse_diff_tail ν (SmoothedTightWitness.smoothed_symmetric μ sym _) N (Nat.succ_pos n) t ht
  obtain ⟨c1,c2⟩ := (show b ≥ min b e ∧ e ≥ min b e from ⟨min_le_left ..,min_le_right ..⟩)
  have bnd (s : ℝ) (h : min b e ≤ s) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg N : 0 ≤ (N:ℝ)))
  have cost := ((strong N (Nat.succ_pos n)).trans (mul_le_mul_of_nonneg_left (bnd b c1) hB.le))
  have cost' := hk.trans (add_le_add cost (bnd e c2))
  apply un.trans ((add_le_add cost' tail).trans ?_)
  change B*Real.exp (-min b e*(N:ℝ)) + Real.exp (-min b e*(N:ℝ)) + _ ≤ _
  rw [show (n:ℝ)+1 = (N:ℝ) by simp [N]]
  linarith

end GameUniqueness.ScoreTails
