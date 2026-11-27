import MatrixGames.LatticeShellNet
import MatrixGames.RowSmallBallTensorization
import MatrixGames.SymmetricLatticeBounds
import MatrixGames.SubgaussianMatrixNorms
import MatrixGames.HeavyCoordinateAuxiliaryLaw
import MatrixGames.SupportDeletionLikelihood

/-! Fixed-mask and fixed-scale estimates for structured unit directions
whose row payoffs coincide. The operator event is used only in a deterministic
inclusion, so no conditional independence is required on it. -/
namespace GameUniqueness.LatticeShellProbability
open MeasureTheory ProbabilityTheory Set Filter Real ActualDeletion ActualSupport
    FairLatticeAnticoncentration WeightedChar
open scoped Topology BigOperators ENNReal

abbrev E (s : ℕ) := EuclideanSpace ℝ (Fin s)

def pay {N s : ℕ} (A : Flat N N) (I J : Fin s ↪ Fin N) (x : E s) (i : Fin s) :=
  ∑ j, x j*A (I i,J j)

def regular {N : ℕ} (A : Flat N N) (M : ℝ) : Prop :=
  ∀ s : ℕ, ∀ I J : Fin s ↪ Fin N, ∀ x : E s, (∑ i, |pay A I J x i|) ≤ M*N*‖x‖

def window (μ : Measure ℝ) (γ : ℝ) (C c H : ℝ) : Prop :=
  ∀ {s : ℕ}, 0<s → ∀ w : Fin s → ℝ, ∀ {α D r : ℝ}, 0<r → H≤D*r → avoids w γ α D →
    ∀ y : ℝ, (projectionLaw μ w).real {z | |z-y|≤r} ≤ C*(r+exp (-c*α^2))

theorem window_of_symmetry (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nontriv : 0<μ {x | x≠(0:ℝ)})
    {γ : ℝ} (hγ : 0<γ) : ∃ C>0, ∃ c>0, ∃ H>0, window μ γ C c H := by
  obtain ⟨A,hA,c,hc,l,hl,sb⟩ := SymmetricLatticeBounds.interval_bound μ sym nontriv hγ
  refine ⟨A+8,by positivity,c,hc,l⁻¹,inv_pos.mpr hl,fun {s} hs w {α D r} hr h sep y => ?_⟩
  have dw : 1/r≤l*D := (div_le_iff₀ hr).mpr (by
    have v := mul_le_mul_of_nonneg_left h hl.le
    rw [mul_inv_cancel₀ hl.ne'] at v; linarith only [v])
  have z := sb hs w sep (div_pos zero_lt_one hr) dw y
  rw [one_div_one_div] at z
  simp only [div_div_eq_mul_div,div_one] at z
  apply z.trans
  nlinarith only [mul_nonneg hA.le (exp_pos (-c*α^2)).le,hr.le]

def shell {s : ℕ} (γ α D : ℝ) : Set (E s) := {x | ‖x‖=1 ∧ (∀ j, 0≤x j) ∧
  avoids (fun j => x j) γ α D ∧ ∃ θ ∈ Icc D (2*D), latticeEnergy (fun i => x i) θ≤α^2}

def event {N s : ℕ} (I J : Fin s ↪ Fin N) (M γ α D : ℝ) : Set (Flat N N) := {A |
  regular A M ∧ ∃ x∈shell γ α D, ∃ y : ℝ, ∀ i, pay A I J x i=y}

theorem fixed_center_vector (μ : Measure ℝ) [IsProbabilityMeasure μ] {N k : ℕ} (hk : 0<k)
    (I J : Fin (k+1) ↪ Fin N) (x : E (k+1)) {r θ : ℝ} (hr : 0<r) (hθ : 0≤θ)
    (hit : ∀ y : ℝ, (projectionLaw μ (fun i => x i)).real {z | |z-y|≤r}≤θ) :
    (law μ N N).real {A | ∃ y : ℝ, ∑ i, |pay A I J x i-y|≤(k+1:ℕ)*r}≤(128*θ)^k := by
  let s := k+1
  let W := Measure.pi fun _ : Fin s => μ
  let Z := fun u : Fin s → ℝ => ∑ j, x j*u j
  have mz : Measurable Z := by unfold Z; fun_prop
  let E := {z : Fin s → Fin s → ℝ | ∃ y : ℝ, ∑ i, |Z (z i)-y|≤(s:ℝ)*r}
  have prob (y : ℝ) : W.real {u | |Z u-y|≤r}≤θ := by
    have mp : MeasurePreserving Z W (projectionLaw μ (fun j => x j)) := ⟨mz,rfl⟩
    exact (congrArg ENNReal.toReal (mp.measure_preimage
      (s:={z : ℝ | |z-y|≤r}) (measurableSet_le (measurable_id.sub_const _).abs measurable_const).nullMeasurableSet)).le.trans (hit y)
  have h := RowSmallBallTensor.l1_free_center W Z mz hr hθ prob k hk
  have mp := (AuxiliaryRowEnergy.curry_board (R:=Fin s) (C:=Fin s) μ).comp (TieRates.iid_restrict μ (I.prodMap J))
  letI : IsProbabilityMeasure W := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin s => μ))
  have finite : (Measure.pi (fun _ : Fin s => W)) E≠⊤ := measure_ne_top _ _
  exact (ENNReal.toReal_mono finite (mp.measure_preimage_le E)).trans h

/-- The probability estimate for one prescribed pair of masks and one shell.
The exponent k for k+1 common row payoffs accounts for the free level. -/
theorem fixed_mask (μ : Measure ℝ) [IsProbabilityMeasure μ] {N k : ℕ} (hk : 0<k)
    (I J : Fin (k+1) ↪ Fin N) {M γ α D r θ : ℝ} (hM : 0≤M) (hD : 0<D) (ha : 0≤α) (ha' : α≤D)
    (hr : 0<r) (hθ : 0≤θ) (rad : M*N*(4*α/D)≤(k+1:ℕ)*r)
    (hit : ∀ x ∈ @shell (k+1) γ α D, ∀ y : ℝ, (projectionLaw μ (fun i => x i)).real {z | |z-y|≤r}≤θ) :
    (law μ N N).real (event I J M γ α D) ≤
      (exp 1*(1+3*D/sqrt (k+1:ℕ)))^(k+1)*(128*θ)^k := by
  classical
  let S := @shell (k+1) γ α D
  obtain ⟨T,mem,card,cover⟩ := LatticeShellNet.internal (Nat.succ_pos k) S hD ha ha'
    (fun _ hx => hx.1) (fun _ hx => hx.2.1) (fun _ hx => hx.2.2.2)
  let E := fun x : LatticeShellNet.E (k+1) => {A | ∃ y : ℝ, ∑ i, |pay A I J x i-y|≤(k+1:ℕ)*r}
  have subset : event I J M γ α D ⊆ ⋃ x ∈ T, E x := by
    rintro A ⟨reg,x,hx,y,eq⟩
    obtain ⟨v,hv,near⟩ := cover x hx
    refine mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hv,y,?_⟩⟩
    have dif (i) : pay A I J v i-y=pay A I J (v-x) i := by
      rw [←eq i]; simp only [pay,PiLp.sub_apply,sub_mul,Finset.sum_sub_distrib]
    simp_rw [dif]
    have vb : ‖v-x‖≤4*α/D := by rwa [←dist_eq_norm,dist_comm]
    exact (reg _ I J _).trans ((mul_le_mul_of_nonneg_left vb (mul_nonneg hM (Nat.cast_nonneg _))).trans rad)
  have bnd := ((measureReal_mono (μ:=law μ N N) subset).trans (measureReal_biUnion_finset_le _ _)).trans
    (Finset.sum_le_sum (fun x hx => fixed_center_vector μ hk I J x hr hθ (hit x (mem hx))))
  rw [Finset.sum_const,nsmul_eq_mul] at bnd
  exact bnd.trans (mul_le_mul_of_nonneg_right card (pow_nonneg (by positivity) k))

/-- Choosing the absolute lattice tolerance first leaves enough exponential
margin for the row and column masks and all scales. The constants depend on
the support fraction u, the first frequency d and the operator bound M. -/
theorem numeric_parameters (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ C c H M u d : ℝ}
    (hC : 0<C) (hc : 0<c) (hH : 0<H) (hM : 0≤M) (hu : 0<u) (hd : 0<d)
    (anti : window μ γ C c H) (cost : ℝ) (hcost : 0<cost) :
    ∃ κ>0, ∃ rate>0, rate≤log 2 ∧ ∃ B>0, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 0<k →
      u*N≤(k+1:ℕ) → ∀ D : ℝ, d*sqrt N≤D → D≤exp (rate*N) →
      let α := κ*sqrt N
      α≤D ∧ ∃ r>0, ∃ θ≥0, M*N*(4*α/D)≤(k+1:ℕ)*r ∧
      (∀ x ∈ @shell (k+1) γ α D, ∀ y : ℝ, (projectionLaw μ (fun i => x i)).real {z | |z-y|≤r}≤θ) ∧
      (exp 1*(1+3*D/sqrt (k+1:ℕ)))^(k+1)*(128*θ)^k≤B*exp (-cost*N) := by
  let A := exp 1*(1/d+3/sqrt u)
  let L := 1+4*M/u
  have hA : 0<A := by dsimp [A]; positivity
  have hL : 1≤L := by dsimp [L]; exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hM) hu.le)
  have hL' := zero_lt_one.trans_le hL
  let G := A*(256*C*L)
  have hG : 0<G := by dsimp [G]; positivity
  let κ := min d (exp ((-(cost+2))/u)/G)
  have hκ : 0<κ := lt_min hd (div_pos (exp_pos _) hG)
  have spend : G*κ≤exp ((-(cost+2))/u) := by
    rw [mul_comm]; exact (le_div_iff₀ hG).mp (min_le_right ..)
  let rate := min (min 1 (log 2)) (c*κ^2)
  have hrate : 0<rate := lt_min (lt_min zero_lt_one (log_pos (by norm_num))) (mul_pos hc (sq_pos_of_pos hκ))
  refine ⟨κ,hκ,rate,hrate,(min_le_left ..).trans (min_le_right ..),A*exp ((cost+2)/u),by positivity,?_⟩
  have rise : Tendsto (fun N : ℕ => sqrt N) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0<1/(2:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rise.eventually_ge_atTop 1,(rise.const_mul_atTop hκ).eventually_ge_atTop (max H 1)] with N sc enough
  intro k hk hs D bot top
  let s := k+1
  let R := sqrt N
  let α := κ*R
  let r := L*α/D
  have eR : R^2=(N:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have r0 : 0<R := zero_lt_one.trans_le sc
  have α1 : 1≤α := (le_max_right H 1).trans enough
  have hh : H≤α := (le_max_left H 1).trans enough
  have al := zero_lt_one.trans_le α1
  have D0 : 0<D := (mul_pos hd r0).trans_le bot
  have rpos : 0<r := div_pos (mul_pos hL' al) D0
  have adr : α≤D := (mul_le_mul_of_nonneg_right (min_le_left d _) r0.le).trans bot
  have prodEq : D*r=L*α := by dsimp [r]; field_simp
  have one : 1≤L*α := one_le_mul_of_one_le_of_one_le hL α1
  have haveH : H≤D*r := by rw [prodEq]; exact hh.trans (le_mul_of_one_le_left al.le hL)
  have err : exp (-c*α^2)≤r := by
    have ge : rate*(N:ℝ)≤c*α^2 := by
      dsimp [α]; rw [mul_pow,eR]
      exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)).trans_eq (mul_assoc ..)
    apply (le_div_iff₀ D0).mpr
    have upper := mul_le_mul_of_nonneg_left top (exp_pos (-c*α^2)).le
    rw [←exp_add] at upper
    exact upper.trans ((exp_le_one_iff.mpr (by linarith)).trans one)
  have ang : M*N*(4*α/D)≤(s:ℝ)*r := by
    have h := (div_le_iff₀ hu).mp (show 4*M/u≤L by dsimp [L]; linarith)
    have lin := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)
    have size := mul_le_mul_of_nonneg_left hs hL'.le
    have co : 4*M*N≤(s:ℝ)*L := by dsimp only [s]; linarith only [size,lin]
    dsimp [r]
    calc _ = (4*M*N)*(α/D) := by ring
         _ ≤ ((s:ℝ)*L)*(α/D) := mul_le_mul_of_nonneg_right co (div_nonneg al.le D0.le)
         _ = _ := by ring
  have win (x : E s) (hx : x∈shell γ α D) (y : ℝ) :
      (projectionLaw μ (fun i => x i)).real {z | |z-y|≤r}≤2*C*r := by
    have t := anti (Nat.succ_pos k) _ rpos haveH hx.2.2.1 y
    exact t.trans (by nlinarith only [mul_le_mul_of_nonneg_left err hC.le])
  refine ⟨adr,r,rpos,2*C*r,by positivity,ang,win,?_⟩
  let X := exp 1*(1+3*D/sqrt s)
  let Y := 128*(2*C*r)
  have xn : 0<X := by dsimp [X]; positivity
  have yn : 0≤Y := by dsimp [Y]; positivity
  have sx : sqrt u*R ≤ sqrt s := by rw [←sqrt_mul hu.le]; exact sqrt_le_sqrt hs
  have rootS : 0<sqrt s := sqrt_pos.mpr (by positivity)
  have xb : X≤A*(D/R) := by
    dsimp only [X,A]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hv : 1≤(1/d)*(D/R) := by
      rw [show (1/d)*(D/R)=D/(d*R) by ring]
      exact (one_le_div (mul_pos hd r0)).mpr bot
    have right : 3*D/sqrt s ≤ (3/sqrt u)*(D/R) := by
      have := div_le_div_of_nonneg_left (show 0≤3*D by positivity) (mul_pos (sqrt_pos.mpr hu) r0) sx
      apply this.trans_eq
      ring
    rw [add_mul]; linarith only [hv,right]
  have xy : X*Y≤exp ((-(cost+2))/u) := by
    apply (mul_le_mul_of_nonneg_right xb yn).trans
    change A*(D/R)*(128*(2*C*(L*(κ*R)/D)))≤_
    rw [show A*(D/R)*(128*(2*C*(L*(κ*R)/D)))=G*κ by dsimp [G]; field_simp; ring]
    exact spend
  have xcost : X≤A*exp (rate*N) := xb.trans (mul_le_mul_of_nonneg_left
    ((div_le_self D0.le sc).trans top) hA.le)
  have pcost := pow_le_pow_left₀ (mul_nonneg xn.le yn) xy k
  rw [←exp_nat_mul] at pcost
  have final : exp (rate*N)*exp ((k:ℝ)*((-(cost+2))/u))≤exp ((cost+2)/u)*exp (-cost*N) := by
    rw [←exp_add,←exp_add,exp_le_exp]
    have bb := mul_le_mul_of_nonneg_right (show rate≤1 from (min_le_left ..).trans (min_le_left ..)) (Nat.cast_nonneg N)
    have spendN := mul_le_mul_of_nonneg_left hs (show 0≤(cost+2)/u by positivity)
    push_cast at spendN
    have eq : ((cost+2)/u)*(u*(N:ℝ))=(cost+2)*N := by field_simp; ring
    rw [eq] at spendN
    simp only [neg_div] at *
    nlinarith only [bb,spendN,Nat.cast_nonneg (α:=ℝ) N]
  change X^(k+1)*Y^k≤_
  rw [pow_succ',mul_assoc,←mul_pow]
  have h := mul_le_mul xcost pcost (pow_nonneg (mul_nonneg xn.le yn) _) (by positivity)
  apply h.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left final hA.le

end GameUniqueness.LatticeShellProbability
