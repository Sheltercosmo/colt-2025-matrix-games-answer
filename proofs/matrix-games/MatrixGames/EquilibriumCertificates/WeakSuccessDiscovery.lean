import MatrixGames.EquilibriumCertificates.StoppedSearchExchange
import MatrixGames.EquilibriumCertificates.CappedReports
import MatrixGames.EquilibriumCertificates.GaussianRiskTransfer
import MatrixGames.EquilibriumCertificates.ScreenedSampling

/-! # Expected discovery cost at arbitrarily small success probabilities -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch
open MeasureTheory Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n m r k J : ℕ}

/-- The finite prior, its locality, and disjoint label intervals are the only
model-specific inputs to the stopped search inequality. -/
structure Planting (n m r k J : ℕ) (ε : ℝ) where
  tag : Cell n m → Option (Fin r × Fin k)
  ref : Marks r k → Board n m
  board : Marks r k → Fin r → Fin J → Board n m
  plant : ∀ M i l a, tag a ≠ some (i,M i) → ref M a.1 a.2 = board M i l a.1 a.2
  changeMark : ∀ M i l u v, u≠i → ∀ a, tag a≠some (u,M u) → tag a≠some (u,v) →
    board M i l a.1 a.2 = board (update M u v) i l a.1 a.2
  labels : ∀ M i l l' p q, Good (board M i l) ε p q → Good (board M i l') ε p q → l=l'

private theorem path_cost {ε : ℝ} (F : Planting n m r k J ε) (P : Rule n m) (z : ℝ)
    (ref : ∀ M, ∃ t, stops P t (exactTape (F.ref M) z))
    (halt : ∀ M i l, ∃ t, stops P t (exactTape (F.board M i l) z)) :
    k*(r-1)*(∑ M, ∑ i, ∑ l, if Good (F.board M i l) ε
      (output P (F.board M i l) z).1 (output P (F.board M i l) z).2 then 1 else 0) ≤
      k*(r-1)*(Fintype.card (Marks r k)*r) + 4*∑ M, ∑ i, ∑ l, endTime P (F.board M i l) z := by
  let valid M i l := Good (F.board M i l) ε (output P (F.board M i l) z).1 (output P (F.board M i l) z).2
  let found M (i : Fin r) : ℕ := if hitTag P F.tag (F.ref M) z (i,M i) then 1 else 0
  let fees M (l : Fin J) (i : Fin r) (u : Fin r) : ℕ :=
    if u≠i ∧ hitTag P F.tag (F.board M i l) z (u,M u) then 1 else 0
  let T M i l := endTime P (F.board M i l) z
  have one M i : (∑ l : Fin J, (if valid M i l then 1 else 0):ℕ) ≤ 1+J*found M i := by
    by_cases h : hitTag P F.tag (F.ref M) z (i,M i)
    · simp only [found,if_pos h,Nat.mul_one]
      apply (Finset.sum_le_sum (s:=Finset.univ) (fun l _ =>
        show (if valid M i l then 1 else 0) ≤ (1:ℕ) by split_ifs <;> decide)).trans
      simp
    · simp only [found,if_neg h,Nat.mul_zero,Nat.add_zero,Finset.sum_boole]
      apply Finset.card_le_one.mpr
      intro v hv w hw
      have gv := (Finset.mem_filter.mp hv).2
      have gw := (Finset.mem_filter.mp hw).2
      have eq l := (planted_unchanged (ref M) (halt M i l) (F.plant M i l) h).2
      change Good _ _ _ _ at gv gw
      rw [←eq v] at gv
      rw [←eq w] at gw
      exact F.labels M i v w _ _ gv gw
  have cross M l : (r-1)*(∑ i, found M i) ≤ 2*∑ i, ∑ u, fees M l i u :=
    reference_to_planted P F.tag _ _ M z (ref M) (fun i => halt M i l) (fun i => F.plant M i l)
  have charges l i : k*(∑ M, ∑ u, fees M l i u) ≤ 2*∑ M, T M i l :=
    stopped_ordinary_discoveries P F.tag _ i z (fun M => halt M i l) (fun M => F.changeMark M i l)
  have b₀ := Finset.sum_le_sum (s:=Finset.univ) (fun M _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one M i))
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at b₀
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one] at b₀
  have b₁ l := Finset.sum_le_sum (s:=Finset.univ) (fun M _ => cross M l)
  have b₂ l := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => charges l i)
  have stage l : k*((r-1)*(∑ M, ∑ i, found M i)) ≤ 4*∑ M, ∑ i, T M i l := by
    have a := b₁ l
    have b := b₂ l
    simp only [←Finset.mul_sum] at a b
    rw [Finset.sum_comm] at a
    rw [Finset.sum_comm (f:=fun M i => ∑ u, fees M l i u)] at a
    rw [Finset.sum_comm (f:=fun i M => T M i l)] at b
    rw [Finset.sum_comm (f:=fun M i => found M i)]
    exact (Nat.mul_le_mul_left k a).trans (by nlinarith [Nat.mul_le_mul_left 2 b])
  have b₃ := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => stage l)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,
    Finset.sum_comm (f:=fun l M => ∑ i, T M i l)] at b₃
  simp_rw [Finset.sum_comm (f:=fun l i => T _ i l)] at b₃
  apply (Nat.mul_le_mul_left (k*(r-1)) b₀).trans
  nlinarith

private theorem seed_stops {ε δ : ℝ} {c : ℝ≥0} {P : Rule n m} (hc : globallyCorrect P c ε δ)
    (A : Board n m) : ∀ᵐ z ∂seedLaw, ∃ t, stops P t (exactTape A z) := by
  have hm : MeasurableSet {ω | ∃ t, stops P t ω} := by
    rw [setOf_exists]; exact MeasurableSet.iUnion (stops_measurable P)
  apply (ae_map_iff (measurable_exactTape A).aemeasurable hm).mp
  rw [map_exactTape A c]; exact (hc A _).1

private theorem valid_iff {ε : ℝ} (P : Rule n m) (A : Board n m) (z : ℝ)
    (h : ∃ t, stops P t (exactTape A z)) : Good A ε (output P A z).1 (output P A z).2 ↔
      exactTape A z ∉ error P A ε := by
  have f := first_end h
  constructor
  · rintro g ⟨t,ft,bad⟩
    have eq : t=endTime P A z := by
      rcases lt_trichotomy t (endTime P A z) with u|u|u
      · exact (f.2 ⟨t,u⟩ ft.1).elim
      · exact u
      · exact (ft.2 ⟨_,u⟩ f.1).elim
    subst t; exact bad g
  · intro no; by_contra bad; exact no ⟨_,f,bad⟩

/-- Some planted board costs a constant times success probability times the
ordinary row-column product, for every globally correct adaptive procedure. -/
theorem weak_planted_cost {ε δ : ℝ} {c : ℝ≥0} {P : Rule n m} (hc : globallyCorrect P c ε δ)
    (F : Planting n m r k J ε) (hr : 2≤r) (hk : 0<k) (hd : 0≤δ) (hd' : δ<1)
    (many : 2 ≤ (J:ℝ)*(1-δ)) :
    ∃ M i l, ENNReal.ofReal ((1-δ)*(r-1:ℕ)*k/16) ≤ expected P (noiseless (F.board M i l) c) := by
  classical
  by_contra! cheap
  let C := Fintype.card (Marks r k)
  let d := r-1
  let α := 1-δ
  have ap : 0<α := sub_pos.mpr hd'
  haveI : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have cp : 0<(C:ℝ) := by exact_mod_cast Fintype.card_pos (α:=Marks r k)
  have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<r-1 by omega)
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have jp : 0<(J:ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h ap.le]
  let Q := Marks r k × Fin r × Fin J
  let A (y : Q) := F.board y.1 y.2.1 y.2.2
  let S (y : Q) := (exactTape (A y) ⁻¹' error P (A y) ε)ᶜ
  let X (y : Q) (z : ℝ) := count P (exactTape (A y) z)
  let ind (y : Q) := (S y).indicator (fun _ => (1:ℝ))
  have hm y : MeasurableSet (S y) := ((measurable_error P _ ε).preimage (measurable_exactTape _)).compl
  have ism y : Integrable (ind y) seedLaw := (integrable_const _).indicator (hm y)
  have xm y : Measurable (X y) := (measurable_count P).comp (measurable_exactTape _)
  have xc y : (∫⁻ z, X y z ∂seedLaw) = expected P (noiseless (A y) c) := by
    rw [expected,←map_exactTape (A y) c,lintegral_map (measurable_count P) (measurable_exactTape _)]
  have xf y : (∫⁻ z, X y z ∂seedLaw) ≠ ⊤ := by
    rw [xc]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cheap y.1 y.2.1 y.2.2).le
  have xi y := integrable_toReal_of_lintegral_ne_top (xm y).aemeasurable (xf y)
  have xiBound y : (∫ z, (X y z).toReal ∂seedLaw) ≤ α*d*k/16 := by
    rw [integral_toReal (xm y).aemeasurable (ae_lt_top' (xm y).aemeasurable (xf y)),xc]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (cheap y.1 y.2.1 y.2.2).le
    rwa [ENNReal.toReal_ofReal (by positivity : 0≤α*d*k/16)] at h
  have seedOne : seedLaw.real univ = 1 := by simp [seedLaw,Measure.real]
  have sBound y : α ≤ ∫ z, ind y z ∂seedLaw := by
    rw [show (∫ z, ind y z ∂seedLaw)=seedLaw.real (S y) from integral_indicator_one (hm y)]
    rw [show S y=(exactTape (A y) ⁻¹' error P (A y) ε)ᶜ from rfl,
      measureReal_compl (by exact (measurable_error P _ _).preimage (measurable_exactTape _)),seedOne,
      Measure.real,←Measure.map_apply (measurable_exactTape (A y)) (measurable_error P _ _),map_exactTape _ c]
    have per := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc (A y) (noiseless (A y) c)).2
    rw [ENNReal.toReal_ofReal hd] at per; dsimp [α]; linarith
  have path : ∀ᵐ z ∂seedLaw, (k:ℝ)*d*(∑ y : Q, ind y z) ≤ k*d*(C*(r:ℝ))+
      4*∑ y : Q, (X y z).toReal := by
    filter_upwards [ae_all_iff.mpr (fun M => seed_stops hc (F.ref M)),
      ae_all_iff.mpr (fun M => ae_all_iff.mpr (fun i => ae_all_iff.mpr
        (fun l => seed_stops hc (F.board M i l))))] with z ref halt
    have p := path_cost F P z ref halt
    have cs y : (X y z).toReal = (endTime P (A y) z:ℝ) := by
      rw [show X y z=count P (exactTape (A y) z) from rfl,
        count_eq_firstStop _ _ (first_end (halt y.1 y.2.1 y.2.2)),ENNReal.toReal_natCast]
    simp_rw [cs]
    have cast := (Nat.cast_le (α:=ℝ)).mpr p
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,Nat.cast_ite] at cast
    simp only [Q,Fintype.sum_prod_type,ind,S,Set.indicator_apply,Set.mem_compl_iff,Set.mem_preimage,A]
    simpa only [valid_iff P _ z (halt _ _ _)] using cast
  have avg := integral_mono_ae (μ:=seedLaw)
    ((integrable_finset_sum _ (fun y _ => ism y)).const_mul ((k:ℝ)*d))
    ((integrable_const _).add ((integrable_finset_sum _ (fun y _ => xi y)).const_mul 4)) path
  change (∫ z, (k:ℝ)*d*(∑ y : Q, ind y z) ∂seedLaw) ≤
    ∫ z, (k:ℝ)*d*(C*(r:ℝ)) + 4*∑ y : Q, (X y z).toReal ∂seedLaw at avg
  rw [integral_const_mul,integral_add (integrable_const _)
    ((integrable_finset_sum _ (fun y _ => xi y)).const_mul 4),integral_const_mul,
    integral_const,seedOne,one_smul,integral_finset_sum _ (fun y _ => ism y),
    integral_const_mul,integral_finset_sum _ (fun y _ => xi y)] at avg
  have cardQ : Fintype.card Q=C*r*J := by simp [Q,C,Nat.mul_assoc]
  have lower := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => sBound y)
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => xiBound y)
  simp only [Finset.sum_const,Finset.card_univ,cardQ,nsmul_eq_mul,Nat.cast_mul] at lower upper
  have total := (mul_le_mul_of_nonneg_left lower (mul_nonneg kp.le dp.le)).trans
    (avg.trans (add_le_add_left (mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ)≤4)) _))
  have factor : 0<(k:ℝ)*d*(C*r) := by positivity
  have red : (J:ℝ)*α ≤ 1+((J:ℝ)*α)/4 := by
    apply (mul_le_mul_iff_of_pos_left factor).mp
    convert total using 1 <;> ring
  change 2 ≤ (J:ℝ)*α at many
  generalize (J:ℝ)*α=y at red many
  linarith

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch

