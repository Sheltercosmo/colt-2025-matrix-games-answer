import MatrixGames.EquilibriumCertificates.CellCoverageLowerBounds

/-! # Finding unknown marks in an adaptive exact-oracle search

Condition on the private random seed. Exchanging one row's mark with an
independent candidate column is an involution. A successful discovery
entails a query of the candidate in the original experiment or a query of
the original mark in the exchanged experiment.
-/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch
open MeasureTheory Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m r k : ℕ}

abbrev Marks (r k : ℕ) := Fin r → Fin k
abbrev Board (n m : ℕ) := Fin n → Fin m → ℝ

def probe (P : Rule n m) (A : Board n m) (z : ℝ) (t : ℕ) :=
  P.cell t (atStage P (exactTape A z) t)

def seen (P : Rule n m) (A : Board n m) (z : ℝ) (u : ℕ) : Finset (Cell n m) :=
  Finset.univ.image (fun t : Fin u => probe P A z t)

theorem mem_seen (P : Rule n m) (A : Board n m) (z : ℝ) (u : ℕ) (a : Cell n m) :
    a∈seen P A z u ↔ ∃ t : Fin u, probe P A z t = a := by simp [seen]

theorem seen_card (P : Rule n m) (A : Board n m) (z : ℝ) (u : ℕ) :
    (seen P A z u).card ≤ u := (Finset.card_image_le).trans_eq (by simp)

theorem histories_agree (P : Rule n m) (A B : Board n m) (z : ℝ) (u : ℕ)
    (h : ∀ t<u, probe P A z t = probe P B z t →
      A (probe P A z t).1 (probe P A z t).2 = B (probe P B z t).1 (probe P B z t).2) :
    atStage P (exactTape A z) u = atStage P (exactTape B z) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have eq := ih (fun t ht => h t (ht.trans u.lt_succ_self))
    have pe : probe P A z u = probe P B z u := congrArg (P.cell u) eq
    have past := congrArg Prod.snd eq
    change history P (exactTape A z) u = history P (exactTape B z) u at past
    refine Prod.ext rfl ?_
    change Function.update (history P (exactTape A z) u) u (A (probe P A z u).1 (probe P A z u).2) =
      Function.update (history P (exactTape B z) u) u (B (probe P B z u).1 (probe P B z u).2)
    rw [h u u.lt_succ_self pe,past]

/-- A transcript can diverge only after meeting a disagreement. The two
excluded cells can be controlled on different experiments. -/
theorem swapped_discovery (P : Rule n m) (A B : Board n m) (z : ℝ) (u : ℕ)
    (x y : Cell n m) (agree : ∀ a : Cell n m, a≠x → a≠y → A a.1 a.2=B a.1 a.2)
    (hit : x∈seen P A z u) : y∈seen P A z u ∨ x∈seen P B z u := by
  by_contra! absent
  have eq t (ht : t≤u) : atStage P (exactTape A z) t = atStage P (exactTape B z) t := by
    apply histories_agree
    intro v hv matchCell
    have va : probe P A z v∈seen P A z u := (mem_seen ..).mpr ⟨⟨v,hv.trans_le ht⟩,rfl⟩
    have vb : probe P B z v∈seen P B z u := (mem_seen ..).mpr ⟨⟨v,hv.trans_le ht⟩,rfl⟩
    rw [←matchCell]
    apply agree
    · intro h; exact absent.2 ((matchCell ▸ h) ▸ vb)
    · intro h; exact absent.1 (h ▸ va)
  obtain ⟨t,find⟩ := (mem_seen ..).mp hit
  apply absent.2 ((mem_seen ..).mpr ⟨t,?_⟩)
  exact (congrArg (P.cell t) (eq t t.isLt.le)).symm.trans find

private def swapMark (i : Fin r) : Marks r k × Fin k ≃ Marks r k × Fin k where
  toFun x := (update x.1 i x.2,x.1 i)
  invFun x := (update x.1 i x.2,x.1 i)
  left_inv x := by simp [update_idem]
  right_inv x := by simp [update_idem]

/-- Uniformly averaging the number of queried marked rows, with the fixed
budget and the full private randomization held fixed. -/
theorem sum_discoveries (P : Rule n m) (B : Marks r k → Board n m)
    (e : Fin r × Fin k ↪ Cell n m)
    (locality : ∀ (M : Marks r k) i v a, a≠e (i,M i) → a≠e (i,v) →
      B M a.1 a.2 = B (update M i v) a.1 a.2)
    (z : ℝ) (u : ℕ) :
    k * (∑ M : Marks r k, ∑ i, if e (i,M i) ∈ seen P (B M) z u then 1 else 0) ≤
      2*Fintype.card (Marks r k)*u := by
  classical
  let H (M : Marks r k) (i : Fin r) (v : Fin k) : ℕ :=
    if e (i,v)∈seen P (B M) z u then 1 else 0
  have inc (i : Fin r) (x : Marks r k × Fin k) :
      H x.1 i (x.1 i) ≤ H x.1 i x.2 + H (swapMark i x).1 i (swapMark i x).2 := by
    by_cases yes : e (i,x.1 i)∈seen P (B x.1) z u
    · obtain yes'|yes' := swapped_discovery P _ _ z u _ _ (locality x.1 i x.2) yes
      · simp [H,yes,yes']
      · simp [H,swapMark,yes,yes']
    · simp [H,yes]
  have row (i : Fin r) : k*(∑ M : Marks r k,H M i (M i)) ≤ 2*∑ M : Marks r k, ∑ v, H M i v := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun (x : Marks r k × Fin k) _ => inc i x)
    rw [Finset.sum_add_distrib,(swapMark i).sum_comp (fun x => H x.1 i x.2)] at h
    simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,←Finset.mul_sum,←two_mul] at h
    exact h
  have one (M : Marks r k) : (∑ i, ∑ v, H M i v) ≤ u := by
    rw [←Fintype.sum_prod_type (fun b : Fin r × Fin k => H M b.1 b.2)]
    change (∑ b : Fin r × Fin k, if e b ∈ seen P (B M) z u then 1 else 0) ≤ u
    rw [Finset.sum_boole]
    apply (Finset.card_le_card_of_injOn (t:=seen P (B M) z u) (fun b => e b)
      (by simp) (by exact e.injective.injOn)).trans
    exact seen_card P _ z u
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_comm] at total
  change _ ≤ _
  apply total.trans
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i M => ∑ v, H M i v)]
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun M _ => one M)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at upper
  simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 upper

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch

