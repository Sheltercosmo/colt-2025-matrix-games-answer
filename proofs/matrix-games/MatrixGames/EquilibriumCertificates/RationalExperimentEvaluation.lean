import MatrixGames.EquilibriumCertificates.FiniteExperimentBellman

/-! # Exact rational evaluation of a finite experiment

The evaluator uses rational arithmetic for every transition, charge and
posterior weight. Zero-probability branches carry weight zero without a
division. The real interpretation of the returned rational is the optimal
price among all randomized history-dependent policies for the supplied
finite experiment.
-/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open Finset
open scoped BigOperators

structure RationalExperiment (I Q Y X F : Type*) [Fintype Y] where
  observation : I → Q → Y → ℚ
  nonnegative : ∀ i q y,0≤observation i q y
  normalized : ∀ i q,∑ y, observation i q y=1
  queryCharge : I → Q → ℚ
  reportCharge : I → X → ℚ
  finalCharge : I → F → ℚ

namespace RationalExperiment
variable {I Q Y X F : Type*} [Fintype I] [Fintype Q] [Fintype Y] [Fintype X] [Fintype F]
variable (E : RationalExperiment I Q Y X F)

noncomputable def toExperiment : Experiment I Q Y X F where
  observation i q := ⟨fun y => (E.observation i q y:ℝ),
    fun y => by dsimp; exact_mod_cast E.nonnegative i q y,by dsimp; exact_mod_cast (E.normalized i q).le⟩
  queryCharge i q := E.queryCharge i q
  reportCharge i x := E.reportCharge i x
  finalCharge i z := E.finalCharge i z

def leastRational {S : Type*} [Fintype S] [Nonempty S] (f : S→ℚ) : ℚ := univ.inf' univ_nonempty f

variable [Nonempty X] [Nonempty F]

def evaluate : ℕ → (I→ℚ) → ℚ
  | 0,w => leastRational (fun z => ∑ i,w i*E.finalCharge i z)
  | k+1,w => leastRational (fun b : X⊕Q => match b with
    | .inl x => ∑ i,w i*E.reportCharge i x
    | .inr q => (∑ i,w i*E.queryCharge i q)+∑ y,evaluate k (fun i => w i*E.observation i q y))

private theorem cast_least {S : Type*} [Fintype S] [Nonempty S] (f : S→ℚ) :
    (leastRational f:ℝ)=least (fun s => (f s:ℝ)) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' (s:=univ) univ_nonempty f
  apply le_antisymm
  · apply Finset.le_inf'; intro i _
    exact_mod_cast (Finset.inf'_le f (mem_univ i))
  · calc
      _ ≤ (f j:ℝ) := Finset.inf'_le _ (mem_univ j)
      _ = _ := by unfold leastRational; rw [← hj]

theorem evaluate_correct (k : ℕ) (w : I→ℚ) :
    (E.evaluate k w:ℝ)=bellman E.toExperiment k (fun i => (w i:ℝ)) := by
  induction k generalizing w with
  | zero =>
    rw [evaluate,bellman,cast_least]
    congr 1
    funext z
    simp [price,toExperiment]
  | succ k ih =>
    rw [evaluate,bellman,cast_least]
    congr 1
    funext b
    cases b with
    | inl x => simp [decisionValue,price,toExperiment]
    | inr q =>
      simp only [decisionValue,price,update,toExperiment,Rat.cast_add,Rat.cast_sum,Rat.cast_mul]
      congr 1
      apply sum_congr rfl
      intro y _
      simpa using ih (fun i => w i*E.observation i q y)

/-- The rational output is an attained optimum even when policies may use
arbitrary real-valued randomized decisions at every history. -/
theorem evaluate_isLeast (k : ℕ) (w : I→ℚ) :
    IsLeast (Set.range fun P : Policy Q Y X F k =>
      price (fun i => (w i:ℝ)) (charge E.toExperiment P)) (E.evaluate k w:ℝ) := by
  rw [evaluate_correct]
  exact bellman_isLeast _ _ _

end RationalExperiment
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
