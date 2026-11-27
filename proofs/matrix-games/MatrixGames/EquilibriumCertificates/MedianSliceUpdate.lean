import MatrixGames.EquilibriumCertificates.SliceEvolution

/-! # Measurable median selection for a majority of valid coordinate updates -/
namespace GameUniqueness.EquilibriumCertificates.ThinGames
open Set MeasureTheory
open scoped BigOperators
noncomputable section

private def lower {T : ℕ} (f : Fin T → ℝ) (i : Fin T) := Finset.univ.filter (fun j => f j≤f i)
private def upper {T : ℕ} (f : Fin T → ℝ) (i : Fin T) := Finset.univ.filter (fun j => f i≤f j)
def middle (d : ℕ) (f : Fin (2*d+1) → ℝ) (i : Fin (2*d+1)) :=
  d+1≤(lower f i).card ∧ d+1≤(upper f i).card

theorem exists_middle (d : ℕ) (f : Fin (2*d+1) → ℝ) : ∃ i,middle d f i := by
  classical
  let s := Finset.univ.filter (fun i => d+1≤(lower f i).card)
  obtain ⟨j,_,top⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have all : lower f j=Finset.univ := by ext i; simp [lower,top i (Finset.mem_univ _)]
  have ns : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [all]; omega⟩⟩
  obtain ⟨i,mem,least⟩ := Finset.exists_min_image s f ns
  refine ⟨i,(Finset.mem_filter.mp mem).2,?_⟩
  let less := Finset.univ.filter (fun j => f j<f i)
  have partition : (upper f i).card+less.card=2*d+1 := by
    simpa only [upper,less,not_le,Finset.card_univ,Fintype.card_fin] using
      Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ) (fun j => f i≤f j)
  by_cases small : d+1≤(upper f i).card
  · exact small
  exfalso
  have many : d+1≤less.card := by omega
  obtain ⟨k,kl,best⟩ := Finset.exists_max_image less f (Finset.card_pos.mp (by omega))
  have incl : less⊆lower f k := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,best x hx⟩
  have ks : k∈s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,many.trans (Finset.card_le_card incl)⟩
  exact (not_lt_of_ge (least k ks)) (Finset.mem_filter.mp kl).2

private theorem measurable_middle {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (f : Ω → Fin (2*d+1) → ℝ)
    (mf : ∀ i,Measurable (fun x => f x i)) (i) : MeasurableSet {x | middle d (f x) i} := by
  classical
  have cnt (g : Ω → Fin (2*d+1) → Prop) (mg : ∀ j,MeasurableSet {x | g x j}) [∀ x,DecidablePred (g x)] :
      Measurable (fun x => (Finset.univ.filter (g x)).card) := by
    simp only [Finset.card_filter]
    exact Finset.measurable_sum _ fun j _ => measurable_const.ite (mg j) measurable_const
  exact (measurableSet_le measurable_const (cnt (fun x j => f x j≤f x i) (fun j => measurableSet_le (mf j) (mf i)))).inter
    (measurableSet_le measurable_const (cnt (fun x j => f x i≤f x j) (fun j => measurableSet_le (mf i) (mf j))))

/-- Select an actual round so that both closed half-lines at its score
contain at least half the observations. Ties require no special treatment. -/
theorem median_selector {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (f : Ω → Fin (2*d+1) → ℝ)
    (mf : ∀ i,Measurable (fun x => f x i)) :
    ∃ i : Ω → Fin (2*d+1),Measurable i ∧ ∀ x,middle d (f x) (i x) := by
  classical
  let index (j : ℕ) : Fin (2*d+1) := ⟨j%(2*d+1),Nat.mod_lt _ (by omega)⟩
  have ex (x) : ∃ j : ℕ,middle d (f x) (index j) := by
    obtain ⟨i,hi⟩ := exists_middle d (f x)
    refine ⟨i.val,?_⟩
    rw [show index i.val=i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]; exact hi
  exact ⟨fun x => index (Nat.find (ex x)),(measurable_of_countable index).comp
    (measurable_find ex (fun j => measurable_middle d f mf (index j))),fun x => Nat.find_spec (ex x)⟩

/-- A median of a strict majority of coordinates in a convex projection
itself admits a feasible completion, regardless of the remaining rounds. -/
theorem update_of_majority {n m : ℕ} (k : Fin m) (b : Fin m → ℝ) (A : Fin n → Fin m → ℝ)
    (a : ℝ) (d : ℕ) (Y : Fin (2*d+1) → Fin m → ℝ) (inside : ∀ i,Y i∈slice k b)
    (bad : Finset (Fin (2*d+1))) (small : bad.card≤d)
    (valid : ∀ i,i∉bad → validUpdate A a k b (Y i)) (i : Fin (2*d+1)) (med : middle d (fun t => Y t k) i) :
    validUpdate A a k b (Y i) := by
  classical
  let f (t) := Y t k
  have pick (s : Finset (Fin (2*d+1))) (sz : d+1≤s.card) : ∃ t∈s,t∉bad := by
    by_contra! no
    have sub : s⊆bad := no
    have := Finset.card_le_card sub; omega
  obtain ⟨l,lh,lg⟩ := pick (lower f i) med.1
  obtain ⟨u,uh,ug⟩ := pick (upper f i) med.2
  obtain ⟨x,xq,hx⟩ := (valid l lg).2
  obtain ⟨y,yq,hy⟩ := (valid u ug).2
  let C := feasible (slice k b) A (sliceValue k b A+2*a)
  let coord : (Fin m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
  have cv : Convex ℝ (coord '' C) := (convex_feasible (convex_slice k b) A _).linear_image coord
  refine ⟨inside i,cv.ordConnected.out (mem_image_of_mem coord xq) (mem_image_of_mem coord yq) ?_⟩
  change x k≤Y i k ∧ Y i k≤y k
  rw [hx,hy]
  exact ⟨(Finset.mem_filter.mp lh).2,(Finset.mem_filter.mp uh).2⟩

end
end GameUniqueness.EquilibriumCertificates.ThinGames
