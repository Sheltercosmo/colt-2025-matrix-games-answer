import MatrixGames.DiscreteConstraintSurplus
import MatrixGames.AtomicDegreeConcentration

/-! A weighted Littlewood–Offord bound for each fixed symmetric law, including a zero atom. -/
namespace GameUniqueness.AtomicBridge
open MeasureTheory Set Finset Real
open scoped Classical BigOperators ENNReal

private theorem signed_level_sparse {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ) (v : ℝ) :
    let B := univ.filter (fun j => x j ≠ 0)
    ((univ.filter fun s : Finset I => signedSum x s = v).card:ℝ) ≤
      2^(Fintype.card I)*(4/sqrt ((B.card:ℝ)+1)) := by
  classical
  let B := univ.filter (fun j => x j ≠ 0)
  let y := fun j : B => x j
  let S := univ.filter fun t : Finset B => signedSum y t=v
  let e := fun s : Finset I => (s.subtype (·∈B),s.subtype (·∉B))
  have restrict (s : Finset I) : signedSum x s = signedSum y (e s).1 := by
    rw [signedSum,←Fintype.sum_subtype_add_sum_subtype (·∈B)]
    have z (j : {j // j∉B}) : x j=0 := by simpa [B] using j.2
    simp [z,signedSum,y,e]
    rw [attach_eq_univ]
    apply Finset.sum_congr _ (fun i _ => rfl)
    ext i; simp
  have card : (univ.filter fun s : Finset I => signedSum x s=v).card ≤
      (S ×ˢ (univ : Finset (Finset {j // j∉B}))).card := by
    apply Finset.card_le_card_of_injOn e
    · intro s hs
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(restrict s).symm.trans (mem_filter.mp hs).2⟩,mem_univ _⟩
    · intro s _ t _ he
      ext j
      by_cases hj : j ∈ B
      · simpa [e] using (show (⟨j,hj⟩:B) ∈ (e s).1 ↔ ⟨j,hj⟩ ∈ (e t).1 by rw [he])
      · simpa [e] using (show (⟨j,hj⟩:{j // j∉B}) ∈ (e s).2 ↔ ⟨j,hj⟩ ∈ (e t).2 by rw [he])
  have hS := signed_level_count y (fun j => (mem_filter.mp j.2).2) v
  have hB := Fintype.card_subtype_compl (·∈B)
  simp only [Fintype.card_coe] at hB hS
  simp only [card_product,card_univ,Fintype.card_finset,hB] at card
  have hc := card.trans (Nat.mul_le_mul_right _ hS)
  have hr : ((univ.filter fun s : Finset I => signedSum x s=v).card:ℝ) ≤
      (B.card.choose (B.card/2):ℝ)*2^(Fintype.card I-B.card) := by exact_mod_cast hc
  apply hr.trans
  have pk := (div_le_iff₀ (by positivity : (0:ℝ)<2^B.card)).mp (binomial_peak B.card)
  have powid : (2:ℝ)^B.card*2^(Fintype.card I-B.card) = 2^(Fintype.card I) := by
    rw [←pow_add,Nat.add_sub_of_le (card_le_univ B)]
  change _ ≤ 2^(Fintype.card I)*(4/sqrt ((B.card:ℝ)+1))
  calc
    _ ≤ (4/sqrt ((B.card:ℝ)+1)*2^B.card)*2^(Fintype.card I-B.card) :=
      mul_le_mul_of_nonneg_right pk (by positivity)
    _ = _ := by rw [mul_assoc,powid,mul_comm]

private theorem thinned_row_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hn : μ.real {0}<1) :
    ∃ C > 0, ∀ (I : Type) [Fintype I] [DecidableEq I] (q : I → ℝ), (∀ j, q j≠0) → ∀ v : ℝ,
      (Measure.pi fun _ : I => μ).real {r | rowDot r q=v} ≤ C/sqrt ((Fintype.card I:ℝ)+1) := by
  let b := (μ.real {0}+1)/2
  have hmb : μ.real {0} < b := by dsimp [b]; linarith
  have hb : b<1 := by dsimp [b]; linarith
  have hb0 : 0≤b := by dsimp [b]; positivity
  obtain ⟨c,hc,tail⟩ := marked_chernoff _ b measureReal_nonneg hmb
  let a := 1-b
  have ha : 0<a := sub_pos.mpr hb
  have ha1 : a≤1 := by dsimp [a]; linarith
  let M := 1+1/c
  have hM : 1≤M := by dsimp [M]; linarith [one_div_pos.mpr hc]
  refine ⟨M+4/sqrt a,by positivity,?_⟩
  intro I _ _ q hq v
  classical
  let k := Fintype.card I
  let P := Measure.pi fun _ : I => μ
  let D : Set (I → ℝ) := {r | rowDot r q=v}
  let bad : Set (I → ℝ) := {r | b*k ≤ ((univ.filter (fun j => r j=0)).card:ℝ)}
  have hbad : MeasurableSet bad := by
    apply measurableSet_le measurable_const
    apply (Measurable.of_discrete : Measurable (fun j : ℕ => (j:ℝ))).comp
    simp_rw [Finset.card_filter]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_const) measurable_const measurable_const
  have hD : MeasurableSet D := measurableSet_eq_fun (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).mul measurable_const) measurable_const
  let f (s : Finset I) (r : I → ℝ) := fun j => if j ∈ s then r j else -r j
  have mp (s : Finset I) : MeasurePreserving (f s) P P := by
    apply BandLaw.preserve_coordinates μ (fun j x => if j ∈ s then x else -x)
    intro j
    by_cases hj : j ∈ s
    · simp only [if_pos hj]; exact MeasurePreserving.id _
    · simpa only [if_neg hj] using sym
  let E := fun s => f s ⁻¹' D
  let F := fun (s : Finset I) => (E s).indicator (fun _ => (1:ℝ))
  have hm (s) : MeasurableSet (E s) := (mp s).measurable hD
  have hi (s) : Integrable (F s) P := (integrable_const _).indicator (hm s)
  have eqi (s) : (∫ r, F s r ∂P) = P.real D := by
    change (∫ r, (E s).indicator (fun _ => (1:ℝ)) r ∂P) = _
    have eqm : P.real (E s)=P.real D :=
      congrArg ENNReal.toReal ((mp s).measure_preimage hD.nullMeasurableSet)
    simpa only [integral_indicator (hm s),integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one] using eqm
  let d := 4/(sqrt a *sqrt ((k:ℝ)+1))
  have hh : 0<d := by dsimp [d]; positivity
  have pt (r : I → ℝ) : (∑ s, F s r) ≤ 2^k*(bad.indicator (fun _ => (1:ℝ)) r+d) := by
    have eqv (s : Finset I) : r ∈ E s ↔ signedSum (fun j => r j*q j) s = v := by
      change (∑ j, (if j∈s then r j else -r j)*q j)=v ↔ _
      simp [signedSum,ite_mul]
    have co : (∑ s, F s r) = ((univ.filter fun s : Finset I => signedSum (fun j => r j*q j) s=v).card:ℝ) := by
      simp [F,Set.indicator_apply,eqv,←Finset.sum_filter]
    rw [co]
    by_cases hr : r∈bad
    · rw [Set.indicator_of_mem hr]
      have top := card_le_univ (univ.filter fun s : Finset I => signedSum (fun j => r j*q j) s=v)
      simp only [Fintype.card_finset] at top
      have htr : ((univ.filter fun s : Finset I => signedSum (fun j => r j*q j) s=v).card:ℝ) ≤ 2^k := by exact_mod_cast top
      exact htr.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    · rw [Set.indicator_of_not_mem hr,zero_add]
      let B := univ.filter fun j => r j*q j ≠ 0
      have he : B = univ.filter (fun j => r j≠0) := by ext j; simp [B,hq]
      have cnt := filter_card_add_filter_neg_card_eq_card (s := (univ:Finset I)) (fun j => r j=0)
      rw [←he,card_univ] at cnt
      have cn : ((univ.filter (fun j => r j=0)).card:ℝ)+B.card = k := by exact_mod_cast cnt
      have outside : ((univ.filter (fun j => r j=0)).card:ℝ) < b*k := lt_of_not_ge hr
      have active : a*((k:ℝ)+1) ≤ (B.card:ℝ)+1 := by dsimp [a] at *; nlinarith
      have hs := Real.sqrt_le_sqrt active
      rw [Real.sqrt_mul ha.le] at hs
      exact (signed_level_sparse (fun j => r j*q j) v).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hs) (by positivity))
  have integral := integral_mono (μ := P) (integrable_finset_sum _ fun s _ => hi s)
    (((integrable_const 1).indicator hbad |>.add (integrable_const d)).const_mul ((2:ℝ)^k)) pt
  rw [integral_finset_sum _ (fun s _ => hi s),integral_const_mul] at integral
  simp only [Pi.add_apply] at integral
  rw [integral_add ((integrable_const 1).indicator hbad) (integrable_const d),integral_indicator hbad] at integral
  simp only [eqi,sum_const,card_univ,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    integral_const,measureReal_restrict_apply_univ,measureReal_univ_eq_one,one_smul,smul_eq_mul,mul_one,one_mul] at integral
  have Ebad : P.real bad ≤ exp (-c*k) := tail ℝ μ {0} (measurableSet_singleton _) le_rfl I
  have ub := (le_of_mul_le_mul_left integral (by positivity : (0:ℝ)<2^k)).trans (add_le_add_right Ebad d)
  have exp_est : exp (-c*k) ≤ M/sqrt ((k:ℝ)+1) := by
    have sk : sqrt ((k:ℝ)+1) ≤ (k:ℝ)+1 := by
      exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (k:ℝ)]⟩
    have M0 : 0≤M := by linarith
    have prod : (k:ℝ)+1 ≤ M*(1+c*k) := by
      dsimp [M]
      field_simp
      apply (le_div_iff₀ hc).mpr
      nlinarith [mul_nonneg hc.le (Nat.cast_nonneg k),mul_nonneg (sq_nonneg c) (Nat.cast_nonneg k)]
    have u := (sk.trans prod).trans (mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (c*k)) M0)
    rw [neg_mul,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))]
    simpa using u
  apply ub.trans ((add_le_add_right exp_est _).trans_eq ?_)
  dsimp [d,k]; field_simp; ring

/-- Point concentration of a positive-weight projection. The constant depends only on
the fixed law and the estimate allows any mass strictly below one at the origin. -/
theorem general_strategy_sperner (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (hn : μ.real {0}<1) :
    ∃ C>0, ∀ (N : ℕ) (q : Fin N → ℝ), IsStrategy q → ∀ v : ℝ,
      (Measure.pi fun _ : Fin N => μ).real {r | rowDot r q=v} ≤
        C/Real.sqrt (((support q).card:ℝ)+1) := by
  obtain ⟨C,hC,H⟩ := thinned_row_bound μ sym hn
  refine ⟨C,hC,?_⟩
  intro N q hq v
  let S := support q
  let f : S → ℝ := fun j => q j
  let E : Set (S → ℝ) := {r | rowDot r f=v}
  let e : S ↪ Fin N := ⟨Subtype.val,Subtype.val_injective⟩
  have hm : MeasurableSet E := measurableSet_eq_fun (Finset.measurable_sum _ fun j _ =>
    (measurable_pi_apply j).mul measurable_const) measurable_const
  have eq : {r | rowDot r q=v} = (fun (r : Fin N → ℝ) j => r (e j)) ⁻¹' E := by
    ext r
    change (∑ j, r j*q j)=v ↔ (∑ j : S, r (e j)*f j)=v
    have hh : (∑ j : S, r (e j)*f j) = ∑ j ∈ S, r j*q j := by
      rw [←sum_attach S,attach_eq_univ]
      rfl
    rw [hh,sum_subset (subset_univ S) (fun j _ hj => ?_)]
    rw [show q j=0 from le_antisymm (le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)) (hq.1 j),mul_zero]
  rw [eq,measureReal_def,(TieRates.iid_restrict μ e).measure_preimage hm.nullMeasurableSet]
  simpa only [Fintype.card_coe] using H S f (fun j => (mem_filter.mp j.property).2.ne') v

end GameUniqueness.AtomicBridge
