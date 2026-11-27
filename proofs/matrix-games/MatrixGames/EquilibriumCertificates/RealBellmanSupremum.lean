import MatrixGames.EquilibriumCertificates.EqualPriceDuality

/-! The Bellman price in extended nonnegative reals equals the ordinary real supremum. -/
namespace GameUniqueness.EquilibriumCertificates.EnvironmentPrior
open FiniteExperiment Finset Set
open scoped BigOperators ENNReal
noncomputable section
variable {T I Q Y O : Type} [Fintype T] [Fintype I] [Fintype Q] [Fintype Y] [Nonempty O] [Nonempty Q]

private theorem defer_bound (o : T→Q→Lottery (Option Y)) (p : I→Q→Lottery (Option Y))
    (g : I→O→Prop) (U : ℝ) (h : ℕ) (c : T→ℝ) (z : I→ℝ) :
    boundedPriorValue (Sum.elim o p) g U h c z ≤ U * ∑ t,c t := by
  cases h with
  | zero => rw [boundedPriorValue_zero]; exact min_le_left .. 
  | succ h => rw [boundedPriorValue_succ]; exact (min_le_left ..).trans (min_le_left ..)

private theorem zero_price (o : T→Q→Lottery (Option Y)) (p : I→Q→Lottery (Option Y))
    (g : I→O→Prop) {U : ℝ} (up : 0≤U) (h : ℕ) (c : T→ℝ) (hp : ∀ i,0≤c i) :
    boundedPriorValue (Sum.elim o p) g U h c (fun _ => 0) = 0 := by
  classical
  have stop (u : T→ℝ) (hu : ∀ i,0≤u i) : stopPrice g U u (fun _ => 0)=0 := by
    have zero : greatestReward g (fun _ => 0)=0 := by simp [greatestReward]
    simp only [stopPrice,zero,sum_const_zero,sub_self,min_eq_right (mul_nonneg up (sum_nonneg fun i _ => hu i))]
  induction h generalizing c with
  | zero => rw [boundedPriorValue_zero,stop c hp]
  | succ h ih =>
    rw [boundedPriorValue_succ,stop c hp,min_eq_left]
    apply add_nonneg (sum_nonneg fun i _ => hp i)
    apply le_inf'; intro q _
    have sub (y : Y) : boundedPriorValue (Sum.elim o p) g U h (fun t => c t*(o t q).mass (some y))
       (fun i => 0*(p i q).mass (some y))=0 := by
      simp only [zero_mul]
      exact ih _ (fun t => mul_nonneg (hp t) ((o t q).nonneg _))
    simp only [Sum.elim_inl,Sum.elim_inr,sub,sum_const_zero,add_zero]
    exact mul_nonneg up (sum_nonneg fun t _ => mul_nonneg (hp t) ((o t q).nonneg _))

theorem equal_value_le_budget {Θ : Type}
    (t : T→Q→Lottery (Option Y)) (p : Θ→Q→Lottery (Option Y)) (g : Θ→O→Prop)
    {U α : ℝ} (ap : 0≤α) (h k : ℕ) : equalValue t p g U h k α ≤ ENNReal.ofReal U := by
  apply iSup_le; intro s
  apply ENNReal.ofReal_le_ofReal
  have ub := defer_bound t (fun j => p (s.environments j)) (fun j => g (s.environments j)) U h s.target.mass
    (fun _ => s.multiplier/k)
  rw [s.target.total,mul_one] at ub
  exact (sub_le_self _ (mul_nonneg ap s.nonnegative)).trans ub

theorem real_equal_value {Θ : Type} [Nonempty Θ] [Nonempty T]
    (t : T→Q→Lottery (Option Y)) (p : Θ→Q→Lottery (Option Y)) (g : Θ→O→Prop)
    {U α : ℝ} (up : 0≤U) (ap : 0<α) (h k : ℕ) :
    (equalValue t p g U h k α).toReal = ⨆ s : EqualPrice T Θ k U α, listPrice t p g U h α s := by
  classical
  let w : EqualPrice T Θ k U α := ⟨pureLottery (Classical.arbitrary T),fun _ => Classical.arbitrary Θ,0,le_rfl,div_nonneg up ap.le⟩
  letI : Nonempty (EqualPrice T Θ k U α) := ⟨w⟩
  let f (s : EqualPrice T Θ k U α) := listPrice t p g U h α s
  have zero : f w=0 := by
    simp only [f,listPrice,w,zero_div,mul_zero,sub_zero]
    exact zero_price _ _ _ up h _ (pureLottery (Classical.arbitrary T)).nonneg
  have bd (s : EqualPrice T Θ k U α) : f s≤U := by
    have ub := defer_bound t (fun j => p (s.environments j)) (fun j => g (s.environments j)) U h s.target.mass (fun _ => s.multiplier/k)
    rw [s.target.total,mul_one] at ub
    exact (sub_le_self _ (mul_nonneg ap.le s.nonnegative)).trans ub
  have bdd : BddAbove (range f) := ⟨U,by rintro _ ⟨s,rfl⟩; exact bd s⟩
  have ge : 0≤⨆ s,f s := zero.symm.le.trans (le_ciSup bdd w)
  unfold equalValue
  rw [ENNReal.toReal_iSup (fun _ => ENNReal.ofReal_ne_top)]
  change (⨆ s,(ENNReal.ofReal (f s)).toReal)=⨆ s,f s
  have post (s) : (ENNReal.ofReal (f s)).toReal=max (f s) 0 := ENNReal.toReal_ofReal'
  simp only [post]
  apply le_antisymm
  · exact ciSup_le (fun s => max_le (le_ciSup bdd s) ge)
  · have bdd' : BddAbove (range fun s => max (f s) 0) := ⟨U,by rintro _ ⟨s,rfl⟩; exact max_le (bd s) up⟩
    exact ciSup_le (fun s => (le_max_left ..).trans (le_ciSup bdd' s))

end
end GameUniqueness.EquilibriumCertificates.EnvironmentPrior
