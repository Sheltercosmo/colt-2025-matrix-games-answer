import MatrixGames.EquilibriumCertificates.FiniteExperimentSeparation

/-! # Drawing a full contingent plan before the observations begin -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open Finset Set
open scoped BigOperators
noncomputable section
universe u
variable {I : Type*} {Q Y X F : Type u} [Fintype I] [Fintype Q] [Fintype Y] [Fintype X] [Fintype F]

def Pure (Q Y X F : Type u) : ℕ→Type u
  | 0 => F
  | k+1 => (X⊕Q) × (Q→Y→Pure Q Y X F k)

instance pureFintype (k : ℕ) : Fintype (Pure Q Y X F k) := by
  classical
  induction k with
  | zero => exact inferInstanceAs (Fintype F)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((X⊕Q) × (Q→Y→Pure Q Y X F k)))

def Pure.policy : {k : ℕ}→Pure Q Y X F k→Policy Q Y X F k
  | 0,p => by classical exact .final (pureLottery p)
  | _+1,p => by classical exact .step (pureLottery p.1) (fun q y => Pure.policy (p.2 q y))

private theorem lottery_eq_pure {S : Type*} [Fintype S] [DecidableEq S] (μ : Lottery S)
    (z : S) (hz : μ.mass z=1) : μ=pureLottery z := by
  have eq (s : S) : μ.mass s=(pureLottery z).mass s := by
    by_cases h : s=z
    · subst s; simpa [pureLottery] using hz
    · have zz : (∑ t∈univ.erase z,μ.mass t)=0 := by
        have a := sum_erase_add (s:=univ) μ.mass (mem_univ z)
        rw [μ.total,hz] at a; linarith
      have le := single_le_sum (fun t (_ : t∈univ.erase z) => μ.nonneg t)
        (mem_erase.mpr ⟨h,mem_univ s⟩)
      rw [zz] at le
      simpa [pureLottery,h] using le_antisymm le (μ.nonneg s)
  cases μ; congr; exact funext eq

omit [Fintype I] [Fintype Y] in
theorem deterministic_is_precommitted (k : ℕ) (P : Policy Q Y X F k) (det : Deterministic P) :
    ∃ p : Pure Q Y X F k,p.policy=P := by
  classical
  induction k with
  | zero =>
    cases P with | final μ =>
      obtain ⟨z,h⟩ := det
      exact ⟨z,congrArg Policy.final (lottery_eq_pure μ z h).symm⟩
  | succ k ih =>
    cases P with | step μ next =>
      obtain ⟨⟨z,hz⟩,sub⟩ := det
      choose subplan eq using fun q y => ih (next q y) (sub q y)
      refine ⟨(z,subplan),?_⟩
      simp only [Pure.policy,eq]
      rw [lottery_eq_pure μ z hz]

private def mixedExperiment (E : Experiment I Q Y X F) (k : ℕ) : Experiment I Unit Unit Unit (Pure Q Y X F k) where
  observation _ _ := pureLottery ()
  queryCharge _ _ := 0
  reportCharge _ _ := 0
  finalCharge i p := charge E p.policy i

/-- A randomized adaptive rule and a private lottery over whole deterministic
contingent plans realize the same possible vectors of per-environment charges.
The lottery is common to all hidden environments. -/
theorem precommitted_plan_representation [Nonempty X] [Nonempty F] (E : Experiment I Q Y X F)
    (k : ℕ) (x : I→ℝ) :
    (∃ P : Policy Q Y X F k,charge E P=x) ↔
      ∃ μ : Lottery (Pure Q Y X F k), ∀ i, (∑ p,μ.mass p*charge E p.policy i)=x i := by
  let M := mixedExperiment E k
  constructor
  · rintro ⟨P,rfl⟩
    have belongs : charge E P∈attainable M 0 := by
      by_contra outside
      obtain ⟨f,u,hp,sep⟩ := geometric_hahn_banach_point_closed (attainable_convex M 0) (attainable_compact M 0).isClosed outside
      classical
      let w (i : I) := f (Pi.single i 1)
      have rep (v : I→ℝ) : price w v=f v := by
        have eq : v=∑ i,v i • (Pi.single i 1 : I→ℝ) := by
          funext j; simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
        calc price w v = ∑ i, f (v i • (Pi.single i 1 : I→ℝ)) := by simp only [price,w,map_smul,smul_eq_mul,mul_comm]
             _ = f v := by rw [←map_sum,←eq]
      obtain ⟨R,det,opt⟩ := bellman_attained E k w
      obtain ⟨p,eq⟩ := deterministic_is_precommitted _ R det
      have pureMem : charge E R∈attainable M 0 := by
        use .final (pureLottery p)
        funext i; simp [M,mixedExperiment,charge,pureLottery,ite_mul,eq]
      have lo := (bellman_lower E k w P)
      rw [←opt,rep,rep] at lo
      exact (not_lt_of_ge lo) (hp.trans (sep _ pureMem))
    obtain ⟨R,eq⟩ := belongs
    cases R with | final μ => exact ⟨μ,fun i => congrFun eq i⟩
  · rintro ⟨μ,eq⟩
    have belongs : (∑ p,μ.mass p • charge E p.policy)∈attainable E k :=
      (attainable_convex E k).sum_mem (fun p _ => μ.nonneg p) μ.total (fun p _ => ⟨p.policy,rfl⟩)
    obtain ⟨P,h⟩ := belongs
    refine ⟨P,h.trans (funext fun i => ?_)⟩
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using eq i

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
