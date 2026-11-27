import MatrixGames.SpernerProjectionBound
import MatrixGames.IndependentConstraintSurplus
import MatrixGames.BinomialSingularityTransform

/-! Finite weighted sign concentration and the resulting cost of surplus
constraints at real optimal vertices on symmetric discrete boards. -/
namespace GameUniqueness.AtomicBridge
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal BigOperators Topology

theorem binomial_peak (k : ℕ) :
    ((k.choose (k/2):ℝ)/(2:ℝ)^k) ≤ 4/Real.sqrt ((k:ℝ)+1) := by
  let m := (k+1)/2
  have hi : k ≤ 2*m := by dsimp [m]; omega
  have lo : 2*m ≤ k+1 := by dsimp [m]; omega
  have hk := (Nat.choose_le_choose (k/2) hi).trans (Nat.choose_le_centralBinom (k/2) m)
  have pw : (4:ℝ)^m ≤ 2*2^k := by
    rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul,mul_comm 2 (2^k:ℝ),←pow_succ]
    exact pow_le_pow_right₀ (by norm_num) lo
  have v : (k.choose (k/2):ℝ)/2^k ≤ 2*BinomialWindow.fraction m := by
    unfold BinomialWindow.fraction
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (m.centralBinom:ℝ) := by exact_mod_cast hk
      _ = ((m.centralBinom:ℝ)/4^m)*4^m := by field_simp
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left pw (show 0≤(m.centralBinom:ℝ)/4^m by positivity)
        linarith
  apply (v.trans (mul_le_mul_of_nonneg_left (BinomialWindow.central_le m) (by norm_num))).trans
  have km : (k:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hi
  have s : Real.sqrt ((k:ℝ)+1) ≤ 2*Real.sqrt ((m:ℝ)+1) := by
    nlinarith [Real.sq_sqrt (show 0≤(k:ℝ)+1 by positivity),
      Real.sq_sqrt (show 0≤(m:ℝ)+1 by positivity),Real.sqrt_nonneg ((k:ℝ)+1),Real.sqrt_nonneg ((m:ℝ)+1)]
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
  linarith

/-- All symmetric laws without a zero atom, including the fair two-point
law, have a weighted point probability bound depending only on support. -/
theorem strategy_sperner (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h0 : μ {0}=0) {N : ℕ}
    (q : Fin N → ℝ) (hq : IsStrategy q) (v : ℝ) :
    (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=v} ≤
      4/Real.sqrt (((support q).card:ℝ)+1) := by
  let H := support q
  let f : H → ℝ := fun j => q j
  let E : Set (H → ℝ) := {r | rowDot r f=v}
  let e : H ↪ Fin N := ⟨Subtype.val,Subtype.val_injective⟩
  have hm : MeasurableSet E := measurableSet_eq_fun (Finset.measurable_sum _ fun j _ =>
    (measurable_pi_apply j).mul measurable_const) measurable_const
  have eq : {r | rowDot r q=v} = (fun (r : Fin N → ℝ) j => r (e j)) ⁻¹' E := by
    ext r
    change (∑ j, r j*q j)=v ↔ (∑ j : H, r (e j)*f j)=v
    have hh : (∑ j : H, r (e j)*f j) = ∑ j ∈ H, r j*q j := by
      rw [←sum_attach H,attach_eq_univ]
      rfl
    rw [hh,sum_subset (subset_univ H) (fun j _ hj => ?_)]
    rw [show q j=0 from le_antisymm (le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)) (hq.1 j),mul_zero]
  rw [eq,measureReal_def,(TieRates.iid_restrict μ e).measure_preimage hm.nullMeasurableSet]
  have bd := rowDot_sperner_full μ sym h0 f (fun j => (mem_filter.mp j.property).2.ne') v
  have rb := ENNReal.toReal_mono (by finiteness) bd
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,Fintype.card_coe] at rb
  norm_num only [ENNReal.toReal_ofNat] at rb
  apply le_trans _ (binomial_peak H.card)
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using rb)

def denseGap (N : ℕ) (s g : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    s*N ≤ ((support q).card:ℝ) ∧ g ≤ (((tightRows A v q).card-(support q).card:ℕ):ℝ)}

/-- A vertex is charged at the fresh-row atom of its own reconstructed
normal and level. Other candidate normals may have arbitrary point masses. -/
def screenedGap (μ : Measure ℝ) (N : ℕ) (g θ : ℝ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
    g ≤ (((tightRows A v q).card-(support q).card:ℕ):ℝ) ∧
    (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=v} ≤ θ}

theorem screenedGap_cost (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) (g θ : ℝ)
    (hθ : 0≤θ) (ht : θ≤1) :
    (iidColumns μ N).real (screenedGap μ N g θ) ≤ (8:ℝ)^N*θ^⌈g⌉₊ := by
  let U := Fin N
  let ν := Measure.pi fun _ : U => μ
  let θ' := ENNReal.ofReal θ
  let Hit : Set (((U → ℝ) × ℝ) × (U → ℝ)) := {z | rowDot z.2 z.1.1 = z.1.2}
  have hm : MeasurableSet Hit := measurableSet_eq_fun (Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp measurable_snd).mul
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))) (measurable_snd.comp measurable_fst)
  let Labels := Finset U × Finset U × Finset U
  let E (z : Labels) := if Disjoint z.1 z.2.2 ∧ ⌈g⌉₊ ≤ z.2.2.card then
    BasisTests.tests ν z.1 z.2.1 z.2.2 Hit θ' else ∅
  have bnd (z : Labels) : iidColumns μ N (E z) ≤ θ'^⌈g⌉₊ := by
    dsimp only [E]
    split_ifs with h
    · exact (BasisTests.test_bound ν z.1 z.2.1 z.2.2 h.1 Hit hm _).trans
        (pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.mpr ht) h.2)
    · simp
  have inc : screenedGap μ N g θ ⊆ ⋃ z : Labels, E z := by
    rintro A ⟨v,p,q,hp,hq,hg,hpoint⟩
    obtain ⟨I,hI,sz,pack_eq⟩ := BasisTests.recover hp hq
    let T := tightRows A v q \ I
    have tst : ⌈g⌉₊ ≤ T.card := by rw [show T.card = _ from card_sdiff hI,sz]; exact Nat.ceil_le.mpr hg
    apply mem_iUnion.mpr ⟨(I,support q,T),?_⟩
    simp only [E,if_pos (show Disjoint I T ∧ _ from ⟨disjoint_sdiff,tst⟩)]
    change ν {r | rowDot r (pack (I,support q) A).1=(pack (I,support q) A).2} ≤ θ' ∧ _
    rw [pack_eq]
    refine ⟨(ENNReal.le_ofReal_iff_toReal_le (by dsimp [ν]; finiteness) hθ).mpr hpoint,?_⟩
    intro i hi
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2
  have bd := (measure_mono (μ := iidColumns μ N) inc).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum bnd))
  rw [tsum_fintype,sum_const,card_univ,nsmul_eq_mul] at bd
  have cnt : (Fintype.card Labels : ℝ≥0∞) = 8^N := by
    simp only [Labels,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,U]
    rw [←mul_pow,←mul_pow]
    norm_num
  rw [cnt] at bd
  have rb := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) bd
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,θ',ENNReal.toReal_ofReal hθ] using rb

/-- Direct union over the defining row basis, support and genuinely fresh
tight rows, preserving the point probability cost to the exact excess. -/
theorem denseGap_cost (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) (s g θ : ℝ)
    (hθ : 0≤θ) (ht : θ≤1)
    (hit : ∀ q : Fin N → ℝ, IsStrategy q → s*N≤((support q).card:ℝ) → ∀ v,
      (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=v}≤θ) :
    (iidColumns μ N).real (denseGap N s g) ≤ (8:ℝ)^N*θ^⌈g⌉₊ := by
  have inc : denseGap N s g ⊆ screenedGap μ N g θ := by
    rintro A ⟨v,p,q,hp,hq,hs,hg⟩
    exact ⟨v,p,q,hp,hq,hg,hit q hq.1.1 hs v⟩
  letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  exact (measureReal_mono inc).trans (screenedGap_cost μ N g θ hθ ht)

/-- A dimension-uniform inverse-square-root bound for single fresh rows
gives exponentially few actual vertices with both linear support and an
excess of order N/log N. The point bound may have any fixed prefactor. -/
theorem denseGap_log_of_point (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : ℝ)
    (hit : ∀ (N : ℕ) (q : Fin N → ℝ), IsStrategy q → ∀ v,
      (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=v} ≤ K/Real.sqrt (((support q).card:ℝ)+1))
    (s : ℝ) (hs : 0<s) : ∀ᶠ N : ℕ in atTop,
    (iidColumns μ N).real (denseGap N s (4*(Real.log 8+1)*N/Real.log N)) ≤ Real.exp (-(N:ℝ)) := by
  have grow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have room := Real.tendsto_exp_atTop.comp (grow.const_mul_atTop (show 0<(1/4:ℝ) by norm_num))
  filter_upwards [room.eventually_ge_atTop (K/Real.sqrt s),eventually_ge_atTop 2] with N hroom hn
  have hn' : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have lp := Real.log_pos hn'
  let u := Real.log N/4
  let g := 4*(Real.log 8+1)*N/Real.log N
  let θ := Real.exp (-u)
  have us : 0≤u := div_nonneg lp.le (by norm_num)
  have hu : K ≤ Real.sqrt s * Real.exp u := by
    change K/Real.sqrt s ≤ Real.exp ((1/4)*Real.log N) at hroom
    rw [show (1/4:ℝ)*Real.log N=u by dsimp [u]; ring] at hroom
    simpa [mul_comm] using (div_le_iff₀ (Real.sqrt_pos.mpr hs)).mp hroom
  have fac : θ*Real.sqrt (s*N) = Real.sqrt s*Real.exp u := by
    rw [Real.sqrt_mul hs.le,Real.sqrt_eq_rpow (N:ℝ),Real.rpow_def_of_pos (by positivity : (0:ℝ)<N)]
    dsimp [θ,u]
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    ring
  have point (q : Fin N → ℝ) (hq : IsStrategy q) (sz : s*N≤((support q).card:ℝ)) (v) :
      (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q = v} ≤ θ := by
    apply (hit N q hq v).trans ((div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr _)
    exact hu.trans (fac.symm.le.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (sz.trans (by linarith))) (Real.exp_pos _).le))
  have bd := denseGap_cost μ N s g θ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr us)) point
  apply bd.trans
  have eq8 : (8:ℝ)^N = Real.exp ((N:ℝ)*Real.log 8) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [eq8,show θ^⌈g⌉₊ = Real.exp ((⌈g⌉₊:ℕ)*(-u)) by rw [Real.exp_nat_mul],
    ←Real.exp_add,Real.exp_le_exp]
  have cost : g*u = (Real.log 8+1)*N := by dsimp [g,u]; field_simp [lp.ne']; ring
  nlinarith [mul_le_mul_of_nonneg_right (Nat.le_ceil g) us]

/-- In particular the discrete fair ±1 game and every symmetric law
with zero probability at the origin obey this exponential bound. -/
theorem denseGap_log (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h0 : μ {0}=0)
    (s : ℝ) (hs : 0<s) : ∀ᶠ N : ℕ in atTop,
      (iidColumns μ N).real (denseGap N s (4*(Real.log 8+1)*N/Real.log N)) ≤ Real.exp (-(N:ℝ)) :=
  denseGap_log_of_point μ 4 (fun _ => strategy_sperner μ sym h0) s hs

/-- With linearly many tight rows, support between a fixed sufficiently
large integer and half the tight-row fraction already incurs exp(-N). -/
theorem medium_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h0 : μ {0}=0) (a : ℝ) (ha : 0<a) :
    ∃ K : ℕ, ∀ N : ℕ, 0<N →
      (iidColumns μ N).real (denseGap N ((K:ℝ)/N) (a*N/2)) ≤ Real.exp (-(N:ℝ)) := by
  let u := 2*(Real.log 8+1)/a
  let θ := Real.exp (-u)
  have hu : 0<u := by dsimp [u]; positivity
  have sq : Tendsto (fun k : ℕ => Real.sqrt ((k:ℝ)+1)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  obtain ⟨K,hK⟩ := ((tendsto_const_nhds (x := (4:ℝ))).div_atTop sq).eventually_lt_const (Real.exp_pos (-u)) |>.exists
  refine ⟨K,?_⟩
  intro N hn
  have size (q : Fin N → ℝ) (hq : IsStrategy q) (hs : ((K:ℝ)/N)*N≤((support q).card:ℝ)) (v) :
      (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=v}≤θ := by
    rw [div_mul_cancel₀ _ (by exact_mod_cast hn.ne')] at hs
    exact (strategy_sperner μ sym h0 q hq v).trans ((div_le_div_of_nonneg_left (by norm_num)
      (Real.sqrt_pos.mpr (by positivity : 0<(K:ℝ)+1)) (Real.sqrt_le_sqrt (by linarith))).trans hK.le)
  have bd := denseGap_cost μ N _ (a*N/2) θ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)) size
  apply bd.trans
  rw [show (8:ℝ)^N = Real.exp ((N:ℝ)*Real.log 8) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
    show θ^⌈a*N/2⌉₊ = Real.exp ((⌈a*N/2⌉₊:ℕ)*(-u)) by rw [Real.exp_nat_mul],
    ←Real.exp_add,Real.exp_le_exp]
  have eq : a*(N:ℝ)/2*u = (Real.log 8+1)*N := by dsimp [u]; field_simp [ha.ne']; ring
  nlinarith [mul_le_mul_of_nonneg_right (Nat.le_ceil (a*N/2)) hu.le]

end GameUniqueness.AtomicBridge
