import MatrixGames.OptimalFaceMeasurability
import MatrixGames.SupportMaskLocalization

/-! The attained minimum and maximum over both optimal faces are Borel.
Consequently a random interval may refer to all equilibria simultaneously. -/
namespace GameUniqueness.SupportRange
open Set MeasureTheory
open scoped Classical

abbrev Board (n : ℕ) := Fin n × Fin n → ℝ
def occurs {n : ℕ} (b : Board n) (k : ℕ) : Prop :=
  ∃ v p q, RowOptimalAt (fun i j => b (i,j)) v p ∧ ColOptimalAt (fun i j => b (i,j)) v q ∧
    ((support p).card = k ∨ (support q).card = k)

theorem measurable_occurs {n : ℕ} [Nonempty (Fin n)] (k : ℕ) :
    MeasurableSet {b : Board n | occurs b k} :=
  measurableSet_exists_support_pair n (fun i j => i = k ∨ j = k)

theorem exists_size {n : ℕ} [Nonempty (Fin n)] (b : Board n) : ∃ k, occurs b k := by
  obtain ⟨v,p,q,hp,hq⟩ := exists_saddle (fun i j => b (i,j))
  exact ⟨_,v,p,q,hp,hq,Or.inl rfl⟩

theorem size_le {n : ℕ} {b : Board n} {k : ℕ} (h : occurs b k) : k ≤ n := by
  obtain ⟨_,p,q,_,_,rfl|rfl⟩ := h
  · simpa using Finset.card_le_univ (support p)
  · simpa using Finset.card_le_univ (support q)

noncomputable def smallest {n : ℕ} [Nonempty (Fin n)] (b : Board n) := Nat.find (exists_size b)
noncomputable def largest {n : ℕ} (b : Board n) := Nat.findGreatest (occurs b) n

theorem endpoints_measurable (n : ℕ) [Nonempty (Fin n)] :
    Measurable (smallest (n := n)) ∧ Measurable (largest (n := n)) :=
  ⟨measurable_find exists_size measurable_occurs,
   measurable_findGreatest (fun k _ => measurable_occurs k)⟩

theorem endpoints_attained {n : ℕ} [Nonempty (Fin n)] (b : Board n) :
    occurs b (smallest b) ∧ occurs b (largest b) := by
  obtain ⟨k,hk⟩ := exists_size b
  exact ⟨Nat.find_spec _,Nat.findGreatest_spec (size_le hk) hk⟩

theorem mem_interval {n : ℕ} [Nonempty (Fin n)] {b : Board n} {k : ℕ} (h : occurs b k) :
    k ∈ Icc (smallest b) (largest b) :=
  ⟨Nat.find_min' _ h,Nat.le_findGreatest (size_le h) h⟩

/-- The common interval covering both complete optimal faces has length at
most twice the maximum surplus, also when either endpoint changes player. -/
theorem width_of_surplus {n : ℕ} [Nonempty (Fin n)] (b : Board n) (d : ℕ)
    (v : ℝ) (p q : Fin n → ℝ)
    (hp : RowOptimalAt (fun i j => b (i,j)) v p)
    (hq : ColOptimalAt (fun i j => b (i,j)) v q)
    (rows : ∀ x, RowOptimalAt (fun i j => b (i,j)) v x →
      (tightCols (fun i j => b (i,j)) v x).card ≤ (support x).card+d)
    (cols : ∀ y, ColOptimalAt (fun i j => b (i,j)) v y →
      (tightRows (fun i j => b (i,j)) v y).card ≤ (support y).card+d) :
    largest b ≤ smallest b + 2*d := by
  obtain ⟨⟨u,x,y,hx,hy,e⟩,⟨w,x',y',hx',hy',e'⟩⟩ := endpoints_attained b
  obtain rfl := saddle_value_unique hp hq hx hy
  obtain rfl := saddle_value_unique hp hq hx' hy'
  have a := support_interval_of_surplus d rows cols hx' hx hy
  have c := support_interval_of_surplus d rows cols hx hx' hy'
  have h := support_interval_of_surplus d rows cols hx hx hy
  rcases e with e|e <;> rcases e' with e'|e' <;> omega

/-- Borel width failure, even for discrete laws and nonunique equilibria. -/
theorem measurable_bad_width {n : ℕ} [Nonempty (Fin n)] (d : ℕ) :
    MeasurableSet {b : Board n | smallest b + d < largest b} :=
  measurableSet_lt ((endpoints_measurable n).1.add_const d) (endpoints_measurable n).2

theorem singleton_of_unique {n : ℕ} [Nonempty (Fin n)] (b : Board n)
    (h : UniqueEqualSupport (fun i j => b (i,j))) : largest b = smallest b := by
  obtain ⟨v,hu,p,q,hp,hq,he⟩ := h
  have eq (k : ℕ) (hh : occurs b k) : k = (support p).card := by
    obtain ⟨w,x,y,hx,hy,e⟩ := hh
    obtain rfl := saddle_value_unique hp hq hx hy
    obtain rfl := hu.1.unique hp hx
    obtain rfl := hu.2.unique hq hy
    rcases e with e|e <;> omega
  exact (eq _ (endpoints_attained b).2).trans (eq _ (endpoints_attained b).1).symm

theorem width_failure_le {n : ℕ} [Nonempty (Fin n)] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d : ℕ) : (Measure.pi fun _ : Fin n × Fin n => μ).real
      {b : Board n | smallest b + d < largest b} ≤
    (Measure.pi fun _ : Fin n × Fin n => μ).real (badSupportBoards n) := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro b h hu
  change smallest b + d < largest b at h
  rw [singleton_of_unique b hu] at h
  omega

end GameUniqueness.SupportRange
