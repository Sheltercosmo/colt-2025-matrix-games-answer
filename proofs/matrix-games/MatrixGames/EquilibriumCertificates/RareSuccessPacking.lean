import MatrixGames.EquilibriumCertificates.StoppedGaussianRareEvents
import MatrixGames.EquilibriumCertificates.PayoffScaleEquivariance
import MatrixGames.EquilibriumCertificates.CappedLikelihoodComparison

/-! # A finite packing lower bound for a named Gaussian instance -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RareEvents
open MeasureTheory Set Function Real
open scoped NNReal ENNReal BigOperators
noncomputable section
variable {n m : ℕ} {I : Type*} [Fintype I] [Nonempty I]

private theorem success_probability {P : Rule n m} {c : ℝ≥0} {ε δ : ℝ}
    (ok : globallyCorrect P c ε δ) (hd : 0≤δ) (A : Fin n→Fin m→ℝ) (E : CellLaws A c) :
    1-δ ≤ (law E).real (stoppedWith P fun x => Good A ε x.1 x.2) := by
  let S := stoppedWith P fun x => Good A ε x.1 x.2
  have all : ∀ᵐ ω ∂law E, ω∈S∪error P A ε := by
    classical
    filter_upwards [(ok A E).1] with ω ex
    let t := Nat.find ex
    have st : firstStop P t ω := ⟨Nat.find_spec ex,fun j => Nat.find_min ex j.isLt⟩
    by_cases g : Good A ε (P.advice t (atStage P ω t)).1 (P.advice t (atStage P ω t)).2
    · exact Or.inl ⟨t,st,g⟩
    · exact Or.inr ⟨t,st,g⟩
  have hun : (law E).real (S∪error P A ε) = 1 := by
    have e : (S∪error P A ε : Set (Tape n m)) =ᵐ[law E] (univ : Set (Tape n m)) := ae_eq_univ.mpr all
    rw [measureReal_congr e,measureReal_univ_eq_one]
  have f := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ok A E).2
  rw [ENNReal.toReal_ofReal hd] at f
  have u := measureReal_union_le (μ:=law E) S (error P A ε)
  rw [hun] at u
  change (law E).real (error P A ε)≤δ at f
  change 1-δ≤(law E).real S; linarith

/-- All family members lie within one entrywise radius of the target, while
each proposed answer can succeed on at most one. The cost is charged at the
target alone, under unit-variance Gaussian data. -/
theorem pointwise_packing (A : Fin n→Fin m→ℝ) (B : I→Fin n→Fin m→ℝ) {ε δ d : ℝ}
    (hd : 0≤δ) (hd' : δ<1) (dist : 0<d) (many : 4≤Fintype.card I*(1-δ))
    (near : ∀ i a b, (B i a b - A a b)^2 ≤ d)
    (apart : ∀ i j p q, Good (B i) ε p q → Good (B j) ε p q → i=j) :
    ENNReal.ofReal ((1-δ)/(2*d)) ≤ pointwise A 1 ε δ := by
  classical
  apply le_iInf; intro Q
  let P := Q.1
  let μ := law (gaussianCells A)
  let S i := stoppedWith P (fun x => Good (B i) ε x.1 x.2)
  have sm i : MeasurableSet (S i) := measurable_stoppedWith P
    (measurable_pair_valid measurable_const measurable_fst measurable_snd ε)
  have dis : Pairwise (Disjoint on S) := by
    intro i j h; apply Set.disjoint_left.mpr
    rintro ω ⟨t,ht,w⟩ ⟨s,hs,v⟩
    rcases lt_trichotomy t s with less|eq|less
    · exact hs.2 ⟨_,less⟩ ht.1
    · subst s; exact h (apart i j _ _ w v)
    · exact ht.2 ⟨_,less⟩ hs.1
  have total : (∑ i,μ.real (S i))≤1 := by
    rw [←measureReal_iUnion_fintype dis sm]
    simpa using measureReal_mono (μ:=μ) (subset_univ (⋃ i,S i))
  have existsSmall : ∃ i, μ.real (S i)≤(1-δ)/4 := by
    by_contra! no
    have strict := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=I)) (fun i _ => no i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at strict
    nlinarith only [many,strict,total]
  obtain ⟨i,prob⟩ := existsSmall
  apply le_trans _ (le_iSup _ (gaussianCells A))
  by_contra! cheap
  let T := (expected P (gaussianCells A)).toReal
  have ne := ne_top_of_lt (cheap.trans_le le_top)
  have cost : expected P (gaussianCells A)≤ENNReal.ofReal T := (ENNReal.ofReal_toReal ne).ge
  have U : MeasurableSet {x : Answer n m | Good (B i) ε x.1 x.2} :=
    measurable_pair_valid measurable_const measurable_fst measurable_snd ε
  have alt := shifted_event_le P A (shiftOf A (B i)) dist.le (fun a => near i a.1 a.2)
    U (Q.2 A (gaussianCells A)).1 ENNReal.toReal_nonneg cost
  have eq : shiftedBoard A id (shiftOf A (B i)) = B i := by funext x y; simp [shiftedBoard,shiftOf]
  rw [eq] at alt
  have succ := success_probability Q.2 hd (B i) (gaussianCells (B i))
  change _ ≤ (law (gaussianCells (B i))).real (S i) at succ
  change (law (gaussianCells (B i))).real (S i) ≤ 2*μ.real (S i)+d*T at alt
  have smallT := (ENNReal.toReal_lt_toReal ne ENNReal.ofReal_ne_top).mpr cheap
  rw [ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hd'.le) (by positivity))] at smallT
  change T < _ at smallT
  have st := (lt_div_iff₀ (by positivity : 0<2*d)).mp smallT
  nlinarith only [succ,alt,prob,st]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.RareEvents

