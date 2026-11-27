import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic

/-! # Finite-prior optimization over adaptive experiment trees

A decision specifies a distribution on reports and queries. After a query,
the continuation observes its outcome, whose law depends on the hidden
environment. The initial weights can include separate copies of an
environment for charging queries and errors. They are propagated without
normalization, including along paths of probability zero. -/

namespace GameUniqueness.EquilibriumCertificates.FiniteExperiment
open Finset
open scoped BigOperators
noncomputable section

structure Lottery (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0≤mass x
  total : ∑ x, mass x=1

/-- Probability of continuing with each observable outcome. Missing mass
terminates the query branch, with its expected charge included at the query. -/
structure SubLottery (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0≤mass x
  total_le : ∑ x, mass x≤1

instance {X : Type*} [Fintype X] : Coe (Lottery X) (SubLottery X) :=
  ⟨fun μ => ⟨μ.mass,μ.nonneg,μ.total.le⟩⟩

@[simp] theorem SubLottery.mass_coe {X : Type*} [Fintype X] (μ : Lottery X) :
    (μ : SubLottery X).mass=μ.mass := rfl

variable {I Q Y X F : Type*} [Fintype I] [Fintype Q] [Fintype Y] [Fintype X] [Fintype F]

def pureLottery [DecidableEq X] (x : X) : Lottery X :=
  ⟨fun y => if y=x then 1 else 0,fun y => by by_cases h : y=x <;> simp [h],by simp⟩

/-- Each node sees only its own history of queries and outcomes. The two
terminal action types allow a forced final abstention or an ordinary fallback. -/
inductive Policy (Q Y X F : Type*) [Fintype Q] [Fintype X] [Fintype F] : ℕ → Type _
  | final : Lottery F → Policy Q Y X F 0
  | step {k : ℕ} : Lottery (X ⊕ Q) → (Q → Y → Policy Q Y X F k) → Policy Q Y X F (k+1)

structure Experiment (I Q Y X F : Type*) [Fintype Y] where
  observation : I → Q → SubLottery Y
  queryCharge : I → Q → ℝ
  reportCharge : I → X → ℝ
  finalCharge : I → F → ℝ

variable (E : Experiment I Q Y X F)

/-- Actual expected cumulative charge at each environment, defined before a
prior is selected. -/
def charge : {k : ℕ} → Policy Q Y X F k → I → ℝ
  | _,.final μ,i => ∑ z, μ.mass z * E.finalCharge i z
  | _,.step μ next,i => ∑ b, μ.mass b * match b with
      | .inl x => E.reportCharge i x
      | .inr q => E.queryCharge i q + ∑ y, (E.observation i q).mass y*charge (next q y) i

def branchCharge {k : ℕ} (next : Q→Y→Policy Q Y X F k) (i : I) : X⊕Q → ℝ
  | .inl x => E.reportCharge i x
  | .inr q => E.queryCharge i q + ∑ y, (E.observation i q).mass y * charge E (next q y) i

omit [Fintype I] in
private theorem charge_step {k : ℕ} (μ : Lottery (X⊕Q)) (next : Q→Y→Policy Q Y X F k) :
    charge E (.step μ next) = fun i => ∑ b, μ.mass b * branchCharge E next i b := by
  funext i
  rw [charge]
  apply sum_congr rfl
  rintro (x|q) _ <;> rfl

omit [Fintype I] in
private theorem charge_final (μ : Lottery F) :
    charge E (.final μ)= fun i => ∑ z, μ.mass z*E.finalCharge i z := by funext i; rw [charge]

def price (w f : I → ℝ) := ∑ i, w i*f i

def update (w : I → ℝ) (q : Q) (y : Y) := fun i => w i*(E.observation i q).mass y

private theorem average_price {S : Type*} [Fintype S] (w : I → ℝ) (μ : Lottery S)
    (v : I → S → ℝ) :
    price w (fun i => ∑ s,μ.mass s*v i s) = ∑ s, μ.mass s * price w (fun i => v i s) := by
  simp only [price,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro i _
  ring

omit [Fintype Q] [Fintype X] [Fintype F] in
private theorem stochastic_step (w : I → ℝ) (q : Q) (v : Y → I → ℝ) :
    price w (fun i => E.queryCharge i q + ∑ y,(E.observation i q).mass y*v y i) =
      price w (fun i => E.queryCharge i q) + ∑ y, price (update E w q y) (v y) := by
  simp only [price,update,mul_add,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  ring

def least {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) := univ.inf' univ_nonempty f

private theorem least_le {S : Type*} [Fintype S] [Nonempty S] (f : S→ℝ) (s : S) :
    least f≤f s := inf'_le f (mem_univ s)

private theorem least_attained {S : Type*} [Fintype S] [Nonempty S] (f : S→ℝ) :
    ∃ s, f s=least f := by
  obtain ⟨s,_,h⟩ := exists_mem_eq_inf' univ_nonempty f
  exact ⟨s,h.symm⟩

private theorem lower_average {S : Type*} [Fintype S] (μ : Lottery S) (f : S → ℝ) {v : ℝ}
    (bound : ∀ s,v≤f s) : v≤ ∑ s, μ.mass s * f s := calc
  _ = ∑ s, μ.mass s*v := by rw [←sum_mul,μ.total,one_mul]
  _ ≤ _ := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (bound s) (μ.nonneg s)

private theorem pure_average {S : Type*} [Fintype S] [DecidableEq S] (f : S→ℝ) (s : S) :
    (∑ y, (pureLottery s).mass y * f y) = f s := by simp [pureLottery,ite_mul]

variable [Nonempty F] [Nonempty X]

def decisionValue (w : I → ℝ) (v : (I → ℝ) → ℝ) : X ⊕ Q → ℝ
  | .inl x => price w (fun i => E.reportCharge i x)
  | .inr q => price w (fun i => E.queryCharge i q) + ∑ y,v (update E w q y)

def bellman : ℕ → (I → ℝ) → ℝ
  | 0,w => least (fun z => price w (fun i => E.finalCharge i z))
  | k+1,w => least (decisionValue E w (bellman k))

/-- Every randomized history-dependent rule pays at least the Bellman value. -/
theorem bellman_lower (k : ℕ) (w : I → ℝ) (P : Policy Q Y X F k) :
    bellman E k w ≤ price w (charge E P) := by
  induction k generalizing w with
  | zero =>
    cases P with
    | final μ =>
      change _ ≤ price w (fun i => ∑ z, μ.mass z * E.finalCharge i z)
      rw [average_price]
      exact lower_average μ _ fun z => least_le _ z
  | succ k ih =>
    cases P with
    | step μ next =>
      rw [charge_step,average_price]
      apply lower_average
      intro b
      refine (least_le (decisionValue E w (bellman E k)) b).trans ?_
      cases b with
      | inl x => exact le_rfl
      | inr q =>
        simp only [branchCharge,decisionValue]
        rw [stochastic_step]
        exact add_le_add_left (sum_le_sum fun y _ => ih _ (next q y)) _

/-- A policy is deterministic if every conditional decision is a point mass. -/
def Deterministic : {k : ℕ} → Policy Q Y X F k → Prop
  | _,.final μ => ∃ z, μ.mass z=1
  | _,.step μ next => (∃ b, μ.mass b=1) ∧ ∀ q y, Deterministic (next q y)

/-- A deterministic policy attains the least aggregate charge even when every
competitor can randomize separately at every observable history. -/
theorem bellman_attained (k : ℕ) (w : I → ℝ) :
    ∃ P : Policy Q Y X F k, Deterministic P ∧ price w (charge E P)=bellman E k w := by
  classical
  induction k generalizing w with
  | zero =>
    obtain ⟨z,hz⟩ := least_attained fun z => price w (fun i => E.finalCharge i z)
    refine ⟨.final (pureLottery z),⟨z,by simp [pureLottery]⟩,?_⟩
    simp only [charge_final,pure_average]
    exact hz
  | succ k ih =>
    choose next det opt using fun q y => ih (update E w q y)
    obtain ⟨b,hb⟩ := least_attained (decisionValue E w (bellman E k))
    refine ⟨.step (pureLottery b) next,⟨⟨b,by simp [pureLottery]⟩,det⟩,?_⟩
    simp only [charge_step,pure_average]
    refine Eq.trans ?_ hb
    cases b with
    | inl x => rfl
    | inr q =>
      simp only [branchCharge,decisionValue]
      rw [stochastic_step]
      exact congrArg (_ + ·) (sum_congr rfl fun y _ => opt q y)

theorem bellman_isLeast (k : ℕ) (w : I → ℝ) :
    IsLeast (Set.range fun P : Policy Q Y X F k => price w (charge E P)) (bellman E k w) := by
  obtain ⟨P,_,h⟩ := bellman_attained E k w
  refine ⟨⟨P,h⟩,?_⟩
  rintro _ ⟨Q,rfl⟩
  exact bellman_lower E k w Q

end
end GameUniqueness.EquilibriumCertificates.FiniteExperiment
