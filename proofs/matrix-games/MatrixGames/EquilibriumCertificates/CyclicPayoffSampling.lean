import MatrixGames.EquilibriumCertificates.MeasurableCubeCertificates

/-! # Uniform payoff estimates along a single cyclic query schedule -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Cyclic
open MeasureTheory ProbabilityTheory Real Set CommonAnswer
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

def visits (t : ℕ) : Cell n m :=
  (Fintype.equivFin (Cell n m)).symm ⟨t%Fintype.card (Cell n m),Nat.mod_lt _ Fintype.card_pos⟩

def address (a : Cell n m) (u : ℕ) := u*Fintype.card (Cell n m)+(Fintype.equivFin _ a).val

theorem visit_address (a : Cell n m) (u : ℕ) : visits (address a u) = a := by
  apply (Fintype.equivFin _).injective
  apply Fin.ext
  simp only [visits,Equiv.apply_symm_apply,address,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (Fintype.equivFin _ a).isLt]

omit [NeZero n] [NeZero m] in
theorem address_lt (a : Cell n m) {u k : ℕ} (hu : u<k) : address a u < n*m*k := by
  have h := (Fintype.equivFin _ a).isLt
  have q := Nat.mul_le_mul_right (Fintype.card (Cell n m)) hu
  unfold address
  rw [Nat.succ_mul] at q
  have size : Fintype.card (Cell n m) = n*m := by simp [Cell]
  exact (Nat.add_lt_add_left h _).trans_le (q.trans_eq (by rw [size,Nat.mul_comm]))

def estimate (k : ℕ) (h : Past) (i : Fin n) (j : Fin m) : ℝ :=
  (∑ u : Fin k, h.2 (address (i,j) u))/k

omit [NeZero n] [NeZero m] in
theorem estimate_measurable (k : ℕ) : Measurable (estimate (n:=n) (m:=m) k) := by
  unfold estimate
  fun_prop

def observations (a : Cell n m) (u : ℕ) (ω : Tape n m) := ω (some (address a u,a))

theorem estimate_at (P : Rule n m) (fixed : ∀ t h, P.cell t h = visits t) (ω : Tape n m)
    (k : ℕ) (i : Fin n) (j : Fin m) :
    estimate k (atStage P ω (n*m*k)) i j = (∑ u : Fin k, observations (i,j) u ω)/k := by
  unfold estimate observations
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  simp only [atStage,history_recorded _ _ (address_lt (i,j) u.isLt),fixed,visit_address]

theorem cube_error (P : Rule n m) (fixed : ∀ t h, P.cell t h = visits t)
    {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) (hc : 0<c)
    {k : ℕ} (hk : 0<k) {r : ℝ} (hr : 0≤r) :
    (law E).real {ω | ¬cube A r (estimate k (atStage P ω (n*m*k)))} ≤
      ((n:ℝ)*m)*(2*exp (-(k:ℝ)*r^2/(2*c))) := by
  classical
  let U (a : Cell n m) := {ω : Tape n m | r < |(∑ u : Fin k, observations a u ω)/k-A a.1 a.2|}
  have each (a : Cell n m) : (law E).real (U a) ≤ 2*exp (-(k:ℝ)*r^2/(2*c)) := by
    let ix : Fin k → Index n m := fun u => some (address a u,a)
    have inj : ix.Injective := by
      intro u v huv
      have he := congrArg Prod.fst (Option.some.inj huv)
      change address a u = address a v at he
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right Fintype.card_pos (Nat.add_right_cancel he))
    apply cell_average_tail (μ:=law E) hk (fun u => observations a u) (A a.1 a.2) hr hc
    · exact ((independent_coordinates E).precomp inj).comp (fun _ z => z-A a.1 a.2)
        (fun _ => measurable_id.sub_const _)
    · intro u
      have hh : HasSubgaussianMGF (fun z => z-A a.1 a.2) c ((law E).map (fun ω => ω (ix u))) := by
        rw [marginal_map]; exact E.proxy a
      exact HasSubgaussianMGF.of_map (μ:=law E) (Y:=fun ω : Tape n m => ω (ix u))
        (X:=fun z => z-A a.1 a.2) (measurable_pi_apply _).aemeasurable hh
  have inc : {ω | ¬cube A r (estimate k (atStage P ω (n*m*k)))} ⊆ ⋃ a, U a := by
    intro ω h
    by_contra absent
    apply h
    intro i j
    rw [estimate_at P fixed]
    exact le_of_not_gt (fun bad => absent (mem_iUnion.mpr ⟨(i,j),bad⟩))
  refine (measureReal_mono inc).trans ((measureReal_iUnion_fintype_le U).trans ?_)
  exact (Finset.sum_le_sum fun a _ => each a).trans_eq (by simp [Cell,nsmul_eq_mul])

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.Cyclic
