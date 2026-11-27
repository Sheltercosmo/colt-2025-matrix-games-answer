import MatrixGames.EquilibriumCertificates.EquilibriumErrorTraces

/-! Trace growth when a report varies and the sampled observations are environments. -/
namespace GameUniqueness.EquilibriumCertificates.EnvironmentPrior
open _root_.EquilibriumCertificates SignTraces ReportLottery Finset
open scoped BigOperators
noncomputable section
variable {X : Type*} [Fintype X] {n m : ℕ}

abbrev Board (n m : ℕ) := Fin n→Fin m→ℝ
abbrev Feature (n m : ℕ) := Option ((Fin n ⊕ Fin m) ⊕ (Fin n × Fin m))

def lift (x : Report n m) (ε : ℝ) : Feature n m→ℝ
  | none => -ε
  | some (.inl i) => i.elim x.1 x.2
  | some (.inr (i,j)) => x.1 i*x.2 j

def coeff (B : Board n m) : Action n m→Feature n m→ℝ
  | _,none => 1
  | .inl _,some (.inl (.inl _)) => 0
  | .inl i,some (.inl (.inr j)) => B i j
  | .inl _,some (.inr (i,j)) => -B i j
  | .inr j,some (.inl (.inl i)) => -B i j
  | .inr _,some (.inl (.inr _)) => 0
  | .inr _,some (.inr (i,j)) => B i j

theorem lift_read (B : Board n m) (x : Report n m) (ε : ℝ) (a : Action n m) :
    (∑ f, coeff B a f*lift x ε f)= -ε + a.elim
      (fun i => rowPay B x.2 i-baseline B x.1 x.2)
      (fun j => baseline B x.1 x.2-colPay B x.1 j) := by
  have base : (∑ i,∑ j, B i j*(x.1 i*x.2 j))=baseline B x.1 x.2 := by
    unfold baseline rowPay
    simp_rw [Finset.mul_sum]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  cases a <;> simp [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,
    coeff,lift,rowPay,colPay,base,Finset.sum_neg_distrib, mul_comm (x.1 _) (B _ _)] <;> ring

open Classical in
def label (B : X→Board n m) (x : Report n m) (ε : ℝ) := univ.filter fun i => ¬Good (B i) ε x.1 x.2
open Classical in
def traces (B : X→Board n m) (ε : ℝ) := univ.filter fun p : Finset X => ∃ x, label B x ε=p
open Classical in
def merged (p : Finset (X×Action n m)) := univ.filter fun i => ∃ a,(i,a)∈p

theorem trace_mem (B : X→Board n m) (x : Report n m) (ε : ℝ) : label B x ε∈traces B ε := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,x,rfl⟩

/-- Malformed reports generate only the all-error mask. The remaining reports
are read in the affine lift (p,q,p⊗q); strict positivity handles exact ties. -/
theorem dual_growth (B : X→Board n m) (ε : ℝ) :
    (traces B ε).card≤(Fintype.card X*(n+m)+1)^(n*m+n+m+1)+1 := by
  classical
  let v (z : X×Action n m) := coeff (B z.1) z.2
  have sub : traces B ε ⊆ insert univ ((SignTraces.traces v).image merged) := by
    intro s hs
    obtain ⟨x,rfl⟩ := (mem_filter.mp hs).2
    by_cases ok : IsStrategy x.1 ∧ IsStrategy x.2
    · apply mem_insert_of_mem <| mem_image.mpr ⟨_,mask_mem v (lift x ε),?_⟩
      ext i
      simp only [merged,mask,label,mem_filter,mem_univ,true_and,v,lift_read,Good,
        ok.1,ok.2,Sum.exists,Sum.elim_inl,Sum.elim_inr,not_and_or,not_forall,not_le]
      exact or_congr (exists_congr fun j => by constructor <;> intro z <;> linarith)
        (exists_congr fun j => by constructor <;> intro z <;> linarith)
    · have eq : label B x ε=univ := by ext i; simp [label,Good,not_and_or] at *; tauto
      simp [eq]
  apply (card_le_card sub).trans
  refine (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans ?_) _)
  simpa [Action,Feature,Fintype.card_option,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using polynomial_growth v

end
end GameUniqueness.EquilibriumCertificates.EnvironmentPrior
