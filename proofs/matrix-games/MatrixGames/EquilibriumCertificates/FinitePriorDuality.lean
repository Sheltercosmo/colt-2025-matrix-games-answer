import MatrixGames.EquilibriumCertificates.FiniteExperimentSeparation
import MatrixGames.EquilibriumCertificates.FinitePriorRecursion

/-! # Normalized cost priors and bounded error prices for adaptive trees -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open Set Finset
open scoped BigOperators
noncomputable section
variable {T I Q Y X F : Type*} [Fintype T] [Fintype I] [Fintype Q] [Fintype Y] [Fintype X] [Fintype F]
  [Nonempty F] [Nonempty X]

private theorem split_price (w : T⊕I→ℝ) (r δ : ℝ) :
    price w (Sum.elim (fun _ => r) (fun _ => δ)) =
      (∑ t,w (.inl t))*r + (∑ i,w (.inr i))*δ := by
  simp [price,Fintype.sum_sum_type,sum_mul]

private theorem normalize_price (w : T⊕I→ℝ) (s : ℝ) (x : T⊕I→ℝ) :
    price (Sum.elim (fun t => w (.inl t)/s) (fun i => w (.inr i)/s)) x = price w x/s := by
  simp only [price,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,add_div,Finset.sum_div]
  congr 1 <;> apply sum_congr rfl <;> intro _ _ <;> ring

/-- The primal is feasible if and only if every normalized pair of price
vectors satisfies its scalar Bellman bound. A policy with zero direct errors
and bounded charges gives an explicit uniform bound on the error-price mass. -/
theorem normalized_prior_duality (E : Experiment (T⊕I) Q Y X F) (k : ℕ)
    {r δ U : ℝ} (hr : 0≤r) (hd : 0<δ)
    (fallback : ∃ P : Policy Q Y X F k, (∀ t,charge E P (.inl t)≤U) ∧ ∀ i,charge E P (.inr i)=0) :
    (∃ P : Policy Q Y X F k, (∀ t,charge E P (.inl t)≤r) ∧ ∀ i,charge E P (.inr i)≤δ) ↔
      ∀ (π : T→ℝ) (e : I→ℝ), (∀ t,0≤π t) → (∑ t,π t)=1 →
        (∀ i,0≤e i) → (∑ i,e i)≤U/δ →
        bellman E k (Sum.elim π e) ≤ r+δ*(∑ i,e i) := by
  let z : T⊕I→ℝ := Sum.elim (fun _ => r) (fun _ => δ)
  have equiv (P : Policy Q Y X F k) : charge E P≤z ↔
      (∀ t,charge E P (.inl t)≤r) ∧ ∀ i,charge E P (.inr i)≤δ := by
    constructor
    · intro h; exact ⟨fun t => h (.inl t),fun i => h (.inr i)⟩
    · rintro ⟨a,b⟩ (t|i); exacts [a t,b i]
  constructor
  · rintro ⟨P,hp⟩ π e nπ total ne _
    have budget := (finite_policy_duality E k z).mp ⟨P,(equiv P).mpr hp⟩
    have out := budget (Sum.elim π e) (fun j => by cases j with | inl t => exact nπ t | inr i => exact ne i)
    rw [show z=Sum.elim (fun _ => r) (fun _ => δ) from rfl,split_price] at out
    simpa only [Sum.elim_inl,Sum.elim_inr,total,one_mul,mul_comm δ] using out
  · intro all
    by_contra! bad
    have impossible : ∀ x∈attainable E k,¬x≤z := by
      rintro x ⟨P,rfl⟩ h
      have p := (equiv P).mp h
      obtain ⟨i,hi⟩ := bad P p.1
      exact (not_lt_of_ge (p.2 i)) hi
    obtain ⟨w,hw,sep⟩ := price_separation (attainable_convex E k) (attainable_compact E k) z impossible
    obtain ⟨P,hC,hE⟩ := fallback
    let s := ∑ t,w (.inl t)
    let l := ∑ i,w (.inr i)
    have sn : 0≤s := sum_nonneg fun t _ => hw _
    have ln : 0≤l := sum_nonneg fun i _ => hw _
    have sf := sep _ ⟨P,rfl⟩
    rw [show z=Sum.elim (fun _ => r) (fun _ => δ) from rfl,split_price] at sf
    have pb : price w (charge E P) ≤ s*U := by
      rw [price,Fintype.sum_sum_type]
      simp only [hE,mul_zero,sum_const_zero,add_zero]
      rw [show s*U=∑ t,w (.inl t)*U from sum_mul ..]
      exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hC t) (hw _)
    have gap : s*r+l*δ < s*U := sf.trans_le pb
    have sp : 0<s := by
      rcases sn.eq_or_lt with eq|pos
      · rw [←eq,zero_mul,zero_mul,zero_add] at gap
        exact False.elim ((not_lt_of_ge (mul_nonneg ln hd.le)) gap)
      · exact pos
    let π : T→ℝ := fun t => w (.inl t)/s
    let e : I→ℝ := fun i => w (.inr i)/s
    have sumπ : (∑ t,π t)=1 := by dsimp [π]; rw [←sum_div]; exact div_self sp.ne'
    have sume : (∑ i,e i)=l/s := by dsimp [e,l]; rw [sum_div]
    have cap : (∑ i,e i)≤U/δ := by
      rw [sume,div_le_div_iff₀ sp hd]
      nlinarith only [gap,mul_nonneg sn hr]
    have ok := all π e (fun t => div_nonneg (hw _) sp.le) sumπ (fun i => div_nonneg (hw _) sp.le) cap
    obtain ⟨R,_,opt⟩ := bellman_attained E k (Sum.elim π e)
    rw [←opt,sume,show price (Sum.elim π e) (charge E R)=price w (charge E R)/s from normalize_price ..] at ok
    have strict := sep _ ⟨R,rfl⟩
    rw [show z=Sum.elim (fun _ => r) (fun _ => δ) from rfl,split_price] at strict
    change s*r+l*δ < price w (charge E R) at strict
    have scal := (div_le_iff₀ sp).mp ok
    have eq : (r+δ*(l/s))*s=s*r+l*δ := by field_simp; ring
    rw [eq] at scal
    exact (not_lt_of_ge scal) strict

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
