import MatrixGames.LatticeShellProbability

namespace GameUniqueness.ShellUnion
open MeasureTheory ProbabilityTheory Set Filter Real ActualDeletion ActualSupport
    FairLatticeAnticoncentration WeightedChar LatticeShellProbability
open scoped BigOperators Topology ENNReal

def plain {N s : ℕ} (I J : Fin s ↪ Fin N) (γ α D : ℝ) : Set (Flat N N) := {A |
  ∃ x ∈ @shell s γ α D, ∃ y : ℝ, ∀ i, pay A I J x i=y}

def ordered {N k : ℕ} (S : Finset (Fin N)) (h : S.card=k) : Fin k ↪ Fin N :=
  (S.orderEmbOfFin h).toEmbedding

/-- A common payoff on equally many rows and columns and a first lattice
resonance somewhere above the initial scale. The masks range over subsets. -/
def bad {N : ℕ} (u γ α base top : ℝ) : Set (Flat N N) := {A |
  ∃ (S T : Finset (Fin N)) (h : T.card=S.card), u*N≤S.card ∧
  ∃ x : E S.card, ‖x‖=1 ∧ (∀ j, 0≤x j) ∧
    avoids (fun j => x j) γ α base ∧ ¬avoids (fun j => x j) γ α top ∧
    ∃ y : ℝ, ∀ i, pay A (ordered S rfl) (ordered T h) x i=y}

private theorem abs_energy_le {s : ℕ} (w : Fin s → ℝ) (t : ℝ) :
    latticeEnergy w |t| ≤ latticeEnergy w t := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  apply Finset.sum_le_sum
  intro i _
  have near := round_le (-t*w i) (-round (t*w i))
  simp only [Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm (round (t*w i):ℝ)] at near
  simpa only [neg_mul] using (sq_le_sq).mpr near

private theorem dyadic {s n : ℕ} (x : E s) {γ α b T : ℝ} (hb : 0<b)
    (first : avoids (fun i => x i) γ α b) (fails : ¬avoids (fun i => x i) γ α T)
    (top : T≤(2:ℝ)^n*b) (hnorm : ‖x‖=1) (hpos : ∀ j,0≤x j) :
    ∃ j : Fin (n+1), (2:ℝ)^j.val*b≤T ∧ x∈shell γ α ((2:ℝ)^j.val*b) := by
  classical
  let P := fun j : ℕ => ¬avoids (fun i => x i) γ α ((2:ℝ)^j*b)
  have ex : ∃ j, P j := ⟨n,fun h => fails (fun t le => h t (le.trans top))⟩
  let m := Nat.find ex
  have hm : P m := Nat.find_spec ex
  have mn : m≤n := Nat.find_min' ex (fun h => fails (fun t le => h t (le.trans top)))
  have nz : m≠0 := by
    rintro eq
    change ¬avoids _ _ _ ((2:ℝ)^m*b) at hm
    rw [eq,pow_zero,one_mul] at hm
    exact hm first
  let j := m-1
  have suc : m=j+1 := by dsimp [j]; omega
  have prev : avoids (fun i => x i) γ α ((2:ℝ)^j*b) := by
    by_contra no; exact Nat.find_min ex (show j<m by omega) no
  have jt : (2:ℝ)^j*b<T := lt_of_not_ge (fun le => fails (fun t h => prev t (h.trans le)))
  refine ⟨⟨j,by omega⟩,jt.le,hnorm,hpos,prev,?_⟩
  change ¬(∀ t : ℝ, |t|≤(2:ℝ)^m*b → _) at hm
  push_neg at hm
  obtain ⟨t,le,short⟩ := hm
  have low : (2:ℝ)^j*b < |t| := lt_of_not_ge (fun tt => (not_lt_of_ge (prev t tt)) short)
  refine ⟨|t|,⟨low.le,?_⟩,(abs_energy_le _ t).trans (short.le.trans (min_le_right ..))⟩
  rw [suc,pow_succ] at le
  linarith only [le]

/-- A fixed-mask bound may carry an arbitrary profile entropy Q^N. -/
def fixedCost (μ : Measure ℝ) (γ M Q : ℝ) (G : ∀ N : ℕ, Set (Flat N N)) : Prop :=
  ∀ {N k : ℕ}, 0<k → ∀ I J : Fin (k+1) ↪ Fin N, ∀ {α D r θ : ℝ},
    0<D → 0≤α → α≤D → 0<r → 0≤θ → M*N*(4*α/D)≤(k+1:ℕ)*r →
    (∀ x ∈ @shell (k+1) γ α D, ∀ y : ℝ, (projectionLaw μ (fun i => x i)).real {z | |z-y|≤r}≤θ) →
    (law μ N N).real (G N∩plain I J γ α D) ≤
    Q^N*((exp 1*(1+3*D/sqrt (k+1:ℕ)))^(k+1)*(128*θ)^k)

/-- Uniform exclusion of all resonances on dense pairs of square masks.
The cost of one regularity event is not repeated in the union. -/
theorem exclusion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u d γ M Q C c H : ℝ} (hu : 0<u) (hd : 0<d) (hM : 0≤M) (hQ : 0<Q)
    (hC : 0<C) (hc : 0<c) (hH : 0<H) (anti : window μ γ C c H)
    (G : ∀ N : ℕ, Set (Flat N N)) (bound : fixedCost μ γ M Q G) :
    ∃ κ>0, ∃ rate>0, ∃ B>0, ∀ᶠ N : ℕ in atTop,
      (law μ N N).real (G N ∩ bad u γ (κ*sqrt N) (d*sqrt N) (exp (rate*N)))≤B*exp (-(N:ℝ)) := by
  classical
  let U := max Q 1
  have hU : 0<U := hQ.trans_le (le_max_left ..)
  let cost := 10+log U
  have hcost : 0<cost := by
    dsimp [cost]; linarith only [log_nonneg (show 1≤U from le_max_right ..)]
  obtain ⟨κ,hκ,rate,hrate,rate2,B,hB,pars⟩ := numeric_parameters μ hC hc hH hM hu hd anti cost hcost
  refine ⟨κ,hκ,rate,hrate,B,hB,?_⟩
  have rise : Tendsto (fun N : ℕ => sqrt N) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0<1/(2:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [pars,(rise.const_mul_atTop hd).eventually_ge_atTop 1,
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hu).eventually_ge_atTop 2] with N p hb hs
  let base := d*sqrt N
  let t := exp (rate*N)
  let α := κ*sqrt N
  have hb' : 0<base := zero_lt_one.trans_le hb
  have top : t≤(2:ℝ)^N*base := by
    have h := exp_le_exp.mpr (mul_le_mul_of_nonneg_right rate2 (Nat.cast_nonneg N))
    rw [show log 2 * (N:ℝ)=(N:ℝ)*log 2 by ring,exp_nat_mul,exp_log (by norm_num : 0<(2:ℝ))] at h
    exact h.trans (le_mul_of_one_le_right (by positivity) hb)
  let labels := Finset (Fin N) × Finset (Fin N) × Fin (N+1)
  let scale := fun (j : Fin (N+1)) => (2:ℝ)^j.val*base
  let V := fun l : labels =>
    if h : l.2.1.card=l.1.card then
      if u*N≤l.1.card ∧ scale l.2.2≤t then G N ∩ plain (ordered l.1 rfl) (ordered l.2.1 h) γ α (scale l.2.2)
      else ∅
    else ∅
  have sub : G N ∩ bad u γ α base t ⊆ ⋃ l : labels, V l := by
    rintro A ⟨g,S,T,h,large,x,xnorm,xpos,ini,fail,y,flat⟩
    obtain ⟨j,jt,xj⟩ := dyadic x hb' ini fail top xnorm xpos
    refine mem_iUnion.mpr ⟨(S,T,j),?_⟩
    have enough : u*N≤S.card ∧ scale j≤t := ⟨large,jt⟩
    simpa only [V,dif_pos h,if_pos enough] using
      (show A∈G N ∩ plain (ordered S rfl) (ordered T h) γ α (scale j) from ⟨g,x,xj,y,flat⟩)
  have onemask {s : ℕ} (I J : Fin s ↪ Fin N) (large : u*N≤s)
      (j : Fin (N+1)) (jt : scale j≤t) :
      (law μ N N).real (G N∩plain I J γ α (scale j))≤Q^N*(B*exp (-cost*N)) := by
    cases s with
    | zero => push_cast at large; linarith only [large,hs]
    | succ k =>
      have hk : 0<k := by
        by_contra no
        have eq : k=0 := Nat.eq_zero_of_not_pos no
        have hsmall : u*N≤1 := by simpa only [eq,zero_add,Nat.cast_one] using large
        linarith only [hsmall,hs]
      have lo : base≤scale j := le_mul_of_one_le_left hb'.le (one_le_pow₀ (by norm_num : 1≤(2:ℝ)))
      obtain ⟨αD,r,hr,θ,hθ,rad,hit,num⟩ := p k hk large (scale j) lo jt
      have h := bound hk I J (hb'.trans_le lo) (mul_nonneg hκ.le (sqrt_nonneg _)) αD hr hθ rad hit
      exact h.trans (mul_le_mul_of_nonneg_left num (pow_nonneg hQ.le _))
  have each (l : labels) : (law μ N N).real (V l)≤Q^N*(B*exp (-cost*N)) := by
    dsimp only [V]
    split
    · rename_i h
      split
      · rename_i cond
        exact onemask _ _ cond.1 _ cond.2
      · rw [measureReal_empty]; positivity
    · rw [measureReal_empty]; positivity
  have prob := ((measureReal_mono (μ:=law μ N N) sub).trans (measureReal_iUnion_fintype_le V)).trans
    (Finset.sum_le_sum (fun l _ => each l))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at prob
  have count : (Fintype.card labels:ℝ)≤(8:ℝ)^N := by
    have nn : ((N+1:ℕ):ℝ)≤(2:ℝ)^N := by exact_mod_cast N.lt_two_pow_self
    simp only [labels,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    calc _ ≤ (2:ℝ)^N*((2:ℝ)^N*(2:ℝ)^N) := by gcongr
         _ = (8:ℝ)^N := by rw [←mul_pow,←mul_pow]; norm_num
  have ent : (8:ℝ)^N*Q^N ≤ exp ((3+log U)*N) := by
    rw [add_mul,exp_add,mul_comm 3,exp_nat_mul,mul_comm (log U),exp_nat_mul,exp_log hU]
    gcongr
    · have two : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
      have := pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)) two 3
      norm_num at this
      simpa only [←exp_nat_mul, Nat.cast_ofNat, mul_one] using this
    · exact le_max_left ..
  apply prob.trans
  calc _ ≤ (8:ℝ)^N*(Q^N*(B*exp (-cost*N))) := mul_le_mul_of_nonneg_right count (by positivity)
       _ = B*(((8:ℝ)^N*Q^N)*exp (-cost*N)) := by ring
       _ ≤ B*(exp ((3+log U)*N)*exp (-cost*N)) := by gcongr
       _ ≤ B*exp (-(N:ℝ)) := by rw [←exp_add]; gcongr; dsimp [cost]; nlinarith only [Nat.cast_nonneg (α:=ℝ) N]

end GameUniqueness.ShellUnion
