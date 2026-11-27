import MatrixGames.AuxiliaryRowEnergy

/-! Quantize only the retained coordinates. A polynomially fine net costs
subexponential cardinality when the retained dimension is O(n^(4/5)). -/
namespace GameUniqueness.AuxiliaryRowEnergy
open MeasureTheory ProbabilityTheory Real Finset Set Residual Shape
open scoped BigOperators NNReal
variable {J : Type*} [Fintype J]

theorem cube_net (J : Type*) [Fintype J] (k : ℕ) (hk : 0<k) :
    ∃ T : Finset (J → ℝ), T.card ≤ (2*k+1)^Fintype.card J ∧
      (∀ w ∈ T, energy w=1) ∧ ∀ w : J → ℝ, energy w=1 →
        ∃ v ∈ T, ∀ j, |w j-v j| ≤ 1/(k:ℝ) := by
  classical
  let U := {w : J → ℝ // energy w=1}
  have bd (w : U) (j : J) : |w.val j| ≤ 1 := by
    have H := (single_le_sum (f := fun i => (w.val i)^2) (fun i _ => sq_nonneg _) (mem_univ j)).trans_eq w.2
    rw [←sq_abs] at H
    nlinarith [abs_nonneg (w.val j)]
  let p (w : U) (j : J) := (w.val j+1)*(k:ℝ)
  have nn (w : U) (j : J) : 0 ≤ p w j := mul_nonneg (by linarith [(abs_le.mp (bd w j)).1]) (Nat.cast_nonneg _)
  let code (w : U) (j : J) : Fin (2*k+1) := ⟨⌊p w j⌋₊,by
    have xle : p w j ≤ (2*k:ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (bd w j)).2]) (Nat.cast_nonneg k)
    exact Nat.lt_succ_of_le (Nat.cast_le.mp ((Nat.floor_le (nn w j)).trans xle))⟩
  let C := Set.range code
  letI : Fintype C := Fintype.ofFinite C
  let rep (c : C) := c.2.choose
  let T := Finset.univ.image fun c : C => (rep c).val
  refine ⟨T,?_,?_,?_⟩
  · have h := (card_image_le (f := fun c : C => (rep c).val) (s := univ)).trans_eq (card_univ)
    exact h.trans (by simpa using Fintype.card_le_of_injective (f := (Subtype.val : C → J → Fin (2*k+1))) Subtype.val_injective)
  · intro w hw
    obtain ⟨c,_,rfl⟩ := mem_image.mp hw
    exact (rep c).2
  · intro w hu
    let W : U := ⟨w,hu⟩
    let c : C := ⟨code W,W,rfl⟩
    refine ⟨_,mem_image_of_mem _ (mem_univ c),?_⟩
    intro j
    have eqn : ⌊p (rep c) j⌋₊ = ⌊p W j⌋₊ := congrArg Fin.val (congrFun c.2.choose_spec j)
    have a := Nat.floor_le (nn W j)
    have a' := Nat.lt_floor_add_one (p W j)
    have b := Nat.floor_le (nn (rep c) j)
    have b' := Nat.lt_floor_add_one (p (rep c) j)
    rw [eqn] at b b'
    rw [le_div_iff₀ (by exact_mod_cast hk),←abs_of_pos (show 0<(k:ℝ) by exact_mod_cast hk),←abs_mul,abs_le]
    change -(1:ℝ) ≤ (W.val j-(rep c).val j)*k ∧ (W.val j-(rep c).val j)*k ≤ 1
    dsimp [p] at a a' b b'
    constructor <;> linarith only [a,a',b,b']

def rowMass {I : Type*} [Fintype I] (A : I → J → ℝ) := ∑ i, ∑ j, |A i j|

theorem energy_error {I : Type*} [Fintype I] (A : I → J → ℝ) {v w : J → ℝ} {ρ D : ℝ}
    (hD : 0 ≤ D) (close : ∀ j, |v j-w j| ≤ ρ) :
    |energy (fun i => clip D (dot (A i) v)) - energy (fun i => clip D (dot (A i) w))| ≤
    (2*D*ρ)*rowMass A := by
  have point (i : I) : |dot (A i) v-dot (A i) w| ≤ ρ*(∑ j, |A i j|) := by
    unfold dot; rw [←sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
    rw [←mul_sub,abs_mul,mul_comm ρ]
    exact mul_le_mul_of_nonneg_left (close j) (abs_nonneg _)
  unfold energy rowMass; rw [←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  let x := clip D (dot (A i) v)
  let y := clip D (dot (A i) w)
  change |x^2-y^2| ≤ _
  rw [sq_sub_sq,abs_mul]
  have xy : |x+y| ≤ 2*D := by
    rw [abs_le]
    have a : 0≤x := le_min hD (le_max_right _ _)
    have b : 0≤y := le_min hD (le_max_right _ _)
    exact ⟨by linarith,by linarith [show x ≤ D from min_le_left ..,show y ≤ D from min_le_left ..]⟩
  have sub := (clip_lipschitz D (dot (A i) v) (dot (A i) w)).trans (point i)
  calc
    _ ≤ (2*D)*(ρ*∑ j, |A i j|) := by
      exact mul_le_mul xy sub (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem mass_upper (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (L : ∀ j, MemLp id 2 (ν j)) (var : ∀ j, ∫ x : ℝ, x^2 ∂ν j = 1)
    (n : ℕ) {u : ℝ} (hu : 0<u) :
    (Measure.pi fun _ : Fin n => Measure.pi ν).real {A | u ≤ rowMass A} ≤
      (n * (Fintype.card J : ℝ))/u := by
  let μ := Measure.pi fun _ : Fin n => Measure.pi ν
  letI : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.pi_univ]⟩
  have mp (i : Fin n) (j : J) :
      MeasurePreserving (fun A : Fin n → J → ℝ => A i j) μ (ν j) :=
    (coordinate ν j).comp (iid_coordinate (Measure.pi ν) i)
  have it (i : Fin n) (j : J) : Integrable (fun A : Fin n → J → ℝ => |A i j|) μ :=
    (((L j).comp_measurePreserving (mp i j)).integrable one_le_two).abs
  have mean (i : Fin n) (j : J) : (∫ A : Fin n → J → ℝ, |A i j| ∂μ) ≤ 1 := by
    have eqn := integral_map (μ := μ) (f := abs (α := ℝ)) (mp i j).measurable.aemeasurable
      measurable_id.abs.aestronglyMeasurable
    rw [(mp i j).map_eq] at eqn
    rw [←eqn]
    have b := integral_mono (μ := ν j) (((L j).integrable one_le_two).abs.const_mul 2)
      ((L j).integrable_sq.add (integrable_const 1)) (fun x : ℝ => by
        change 2*|x| ≤ x^2+1
        nlinarith [sq_nonneg (|x|-1),sq_abs x])
    have sqi : Integrable (fun x : ℝ => x^2) (ν j) := (L j).integrable_sq
    simp only [Pi.add_apply,integral_const_mul,id_eq] at b
    rw [integral_add sqi (integrable_const 1),var] at b
    simp only [integral_const,measureReal_univ_eq_one,one_smul] at b
    linarith
  have ri (i : Fin n) := integrable_finset_sum Finset.univ fun j _ => it i j
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := rowMass)
    (ae_of_all _ fun A => sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg (A i j))
    (integrable_finset_sum Finset.univ fun i _ => ri i) u
  apply (le_div_iff₀ hu).2
  rw [mul_comm]
  apply h.trans
  unfold rowMass
  rw [integral_finset_sum _ (fun i _ => ri i)]
  simp_rw [integral_finset_sum _ (fun j _ => it _ j)]
  simpa using sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    sum_le_sum (s := Finset.univ) (fun (j : J) _ => mean i j))

/-- A genuine all-directions bound for the auxiliary row block, including the
unit vectors selected from the realization of the entire matrix. -/
theorem all_of_means (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (L : ∀ j, MemLp id 2 (ν j)) (var : ∀ j, ∫ x : ℝ, x^2 ∂ν j = 1) (n k : ℕ) (hn : 0<n) (hk : 0<k)
    {D a q gap u : ℝ} (hd : 0<D) (hgap : 0≤gap) (hu : 0<u)
    (cal : ∀ w, energy w=1 → a+gap ≤ ∫ r, (clip D (dot r w))^2 ∂Measure.pi ν)
    (margin : n*q+(2*D*(1/k))*u ≤ n*a) :
    (Measure.pi fun _ : Fin n => Measure.pi ν).real
      {A | ∃ w, energy w=1 ∧ energy (fun i => clip D (dot (A i) w)) ≤ n*q} ≤
      (2*k+1 : ℕ)^(Fintype.card J) * exp (-(n:ℝ)*gap^2/(2*D^4)) +
        (n*(Fintype.card J : ℝ))/u := by
  classical
  obtain ⟨T,car,unit,cover⟩ := cube_net J k hk
  let μ := Measure.pi fun _ : Fin n => Measure.pi ν
  letI : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.pi_univ]⟩
  let E := fun (A : Fin n → J → ℝ) w => energy (fun i => clip D (dot (A i) w))
  have inc : {A : Fin n → J → ℝ | ∃ w, energy w=1 ∧ E A w ≤ n*q} ⊆
      {A | ∃ t : T, E A (t : J → ℝ) ≤ n*a} ∪ {A | u ≤ rowMass A} := by
    rintro A ⟨w,hw,hwq⟩
    by_cases hm : u ≤ rowMass A
    · exact Or.inr hm
    obtain ⟨v,hv,hvw⟩ := cover w hw
    have err := energy_error A hd.le hvw
    have er : E A v - E A w ≤ 2*D*(1/k)*rowMass A := by
      simpa only [neg_sub] using (neg_le_abs _).trans err
    exact Or.inl ⟨⟨v,hv⟩,by
      linarith only [er,hwq,margin,mul_le_mul_of_nonneg_left (le_of_not_ge hm) (show 0 ≤ 2*D*(1/k) by positivity)]⟩
  have net := net_of_means ν (fun t : T => (t : J → ℝ)) n hn hd hgap
    (fun t => cal _ (unit _ t.property))
  have cc : (Fintype.card T : ℝ) ≤ ((2*k+1:ℕ):ℝ)^(Fintype.card J) := by
    exact_mod_cast (show Fintype.card T ≤ (2*k+1)^Fintype.card J by simpa using car)
  exact (measureReal_mono (μ := μ) inc).trans ((measureReal_union_le _ _).trans
    (add_le_add (net.trans (mul_le_mul_of_nonneg_right cc (exp_pos _).le)) (mass_upper ν L var n hu)))

theorem all_directions (ν : J → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (sym : ∀ j, MeasurePreserving (fun t : ℝ => -t) (ν j) (ν j))
    (L : ∀ j, MemLp id 2 (ν j)) (cent : ∀ j, ∫ x : ℝ, x ∂ν j = 0)
    (var : ∀ j, ∫ x : ℝ, x^2 ∂ν j = 1) {b : ℝ≥0}
    (sg : ∀ j, HasSubgaussianMGF id b (ν j)) (n k : ℕ) (hn : 0<n) (hk : 0<k)
    {D a q gap u : ℝ} (hd : 0<D) (hgap : 0≤gap) (hu : 0<u)
    (cal : a+gap ≤ 1/2-(24/D^2)*exp ((b:ℝ)/2))
    (margin : n*q+(2*D*(1/k))*u ≤ n*a) :
    (Measure.pi fun _ : Fin n => Measure.pi ν).real
      {A | ∃ w, energy w=1 ∧ energy (fun i => clip D (dot (A i) w)) ≤ n*q} ≤
      (2*k+1 : ℕ)^(Fintype.card J) * exp (-(n:ℝ)*gap^2/(2*D^4)) +
        (n*(Fintype.card J : ℝ))/u := by
  exact all_of_means ν L var n k hn hk hd hgap hu
    (fun w hw => cal.trans (mean_energy ν sym L cent var sg w hw hd)) margin

end GameUniqueness.AuxiliaryRowEnergy
