import MatrixGames.ObservableNonuniquenessBound

/-! A deleted-data certificate can use the omitted row's index inside the
basis, provided its candidate vector and level are recovered without that row. -/
namespace GameUniqueness.DeletedPointCertificates
open MeasureTheory Set Filter Real ActualDeletion ActualSupport VertexLatticeBounds
open scoped BigOperators Topology ENNReal

def zeroFill {C : Type*} {n : ℕ} (i : Fin (n+1)) (data : Fin n → C → ℝ) : Fin (n+1) → C → ℝ :=
  i.insertNth (α:=fun _ => C → ℝ) 0 data

theorem enumerate {C : Type*} [Fintype C] {n : ℕ} (ν : Measure (C → ℝ)) [IsProbabilityMeasure ν]
    (pool : Fin (n+1) → (Fin n → C → ℝ) → Finset (BasisMasks (Fin (n+1)) C))
    (meas : ∀ i k, MeasurableSet {d | k∈pool i d}) (L : ℕ) (cap : ∀ i d, (pool i d).card≤L)
    (p₀ : ℝ≥0∞) (bad exc : Set (Fin (n+1) → C → ℝ))
    (cert : ∀ A∈bad, A∉exc → ∃ i, ∃ k∈pool i (omitRow i A),
      let c := pack k (zeroFill i (omitRow i A))
      rowDot (A i) c.1=c.2 ∧ ν {r | rowDot r c.1=c.2}≤p₀) :
    (Measure.pi fun _ : Fin (n+1) => ν) bad ≤
      (Measure.pi fun _ : Fin (n+1) => ν) exc + (n+1:ℕ)*(L*p₀) := by
  classical
  let D := Fin n → C → ℝ
  let K := BasisMasks (Fin (n+1)) C
  let raw (i : Fin (n+1)) (k : K) := {z : D × (C → ℝ) |
    rowDot z.2 (pack k (zeroFill i z.1)).1=(pack k (zeroFill i z.1)).2}
  have mfill (i a : Fin (n+1)) (j : C) : Measurable (fun d : D => zeroFill i d a j) := by
    by_cases same : a=i
    · subst a; simp [zeroFill,Fin.insertNth_apply_same]
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq same
    simpa only [zeroFill,Fin.insertNth_apply_succAbove] using (measurable_pi_apply j).comp (measurable_pi_apply l)
  have mraw (i) (k : K) : MeasurableSet (raw i k) := by
    have m := (pack_meas k (zeroFill i) (mfill i)).comp (measurable_fst : Measurable (@Prod.fst D (C → ℝ)))
    apply measurableSet_eq_fun _ m.snd
    exact Finset.measurable_sum _ (fun j _ => ((measurable_pi_apply j).comp measurable_snd).mul ((measurable_pi_apply j).comp m.fst))
  let hit (i : Fin (n+1)) := ⋃ k : K,
    ({z : D × (C → ℝ) | k∈pool i z.1}∩{z | ν (Prod.mk z.1 ⁻¹' raw i k)≤p₀}) ∩ raw i k
  have mhit (i) : MeasurableSet (hit i) := MeasurableSet.iUnion (fun k =>
    (((meas i k).preimage measurable_fst).inter (measurableSet_le
      ((measurable_measure_prodMk_left (mraw i k)).comp measurable_fst) measurable_const)).inter (mraw i k))
  have fiber (i d) : ν (Prod.mk d ⁻¹' hit i)≤L*p₀ := by
    let E (k : K) := if ν (Prod.mk d ⁻¹' raw i k)≤p₀ then Prod.mk d ⁻¹' raw i k else ∅
    have ok (k) : ν (E k)≤p₀ := by dsimp only [E]; split_ifs with h; exact h; simp
    have inc : Prod.mk d ⁻¹' hit i ⊆ ⋃ k∈pool i d, E k := by
      rintro z hz
      obtain ⟨k,⟨mem,good⟩,h⟩ := mem_iUnion.mp hz
      change ν (Prod.mk d ⁻¹' raw i k)≤p₀ at good
      exact mem_iUnion₂.mpr ⟨k,mem,by simpa only [E,if_pos good] using h⟩
    apply ((measure_mono inc).trans (measure_biUnion_finset_le _ _)).trans
    exact (Finset.sum_le_sum (fun k _ => ok k)).trans (by
      simpa using mul_le_mul_right' (Nat.cast_le.mpr (cap i d) : _≤(L:ℝ≥0∞)) p₀)
  apply iid_deletion_list_bound ν id hit mhit _ fiber bad exc
  intro A hb
  by_cases away : A∈exc
  · exact Or.inl away
  obtain ⟨i,k,mem,eq,small⟩ := cert A hb away
  exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨k,⟨mem,small⟩,eq⟩⟩)

theorem finite (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (e : ℝ) (he : 0<e)
    (Z : Set (Fin (n+1) → Fin (n+1) → ℝ)) (W : Set (Flat (n+1) (n+1)))
    (pool : Fin (n+1) → (Fin n → Fin (n+1) → ℝ) → Finset (BasisMasks (Fin (n+1)) (Fin (n+1))))
    (meas : ∀ i k, MeasurableSet {d | k∈pool i d})
    (cap : ∀ i d, (pool i d).card≤⌊exp ((e/2)*(n+1:ℕ))⌋₊)
    (cert : ∀ A∈Z, (fun ij : Fin (n+1) × Fin (n+1) => A ij.1 ij.2)∈W →
      ∃ v p q, RowOptimalAt A v p ∧ IsVertex (ColOptimalAt A v) q ∧
        (1/4:ℝ)*(n+1:ℕ)≤((support q).card:ℝ) ∧ ∃ i, ∃ k∈pool i (omitRow i A),
          pack k (zeroFill i (omitRow i A))=(q,v) ∧ rowDot (A i) q=v) :
    let N := n+1
    (iidColumns μ N).real Z≤(law μ N N).real Wᶜ+(iidColumns μ N).real (badVertices μ N (1/4) e)+
      (4/e)*exp (-(e/4)*N) := by
  let N := n+1
  let ν := Measure.pi fun _ : Fin N => μ
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ))
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := ⟨by simp [P,iidColumns,Measure.pi_univ]⟩
  let F := fun A : Fin N → Fin N → ℝ => fun ij : Fin N × Fin N => A ij.1 ij.2
  let V := badVertices μ N (1/4) e
  let exc := F ⁻¹' Wᶜ ∪ V
  let L := ⌊exp ((e/2)*N)⌋₊
  let p₀ := ENNReal.ofReal (exp (-e*N))
  have one := enumerate ν pool meas L cap p₀ Z exc (by
    intro A hz away
    have good : F A∈W := Classical.byContradiction (fun h => away (Or.inl h))
    obtain ⟨v,p,q,hp,hq,large,i,k,mem,eq,on⟩ := cert A hz good
    refine ⟨i,k,mem,?_⟩
    dsimp only
    rw [eq]
    refine ⟨on,?_⟩
    have sm : ν.real {r | rowDot r q=v}≤exp (-e*N) := le_of_not_gt
      (fun h => away (Or.inr ⟨v,p,q,v,hp,hq,large,h⟩))
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal sm))
  change P Z≤P exc+(N:ℝ≥0∞)*(L*p₀) at one
  have fin : P exc+(N:ℝ≥0∞)*(L*p₀)≠⊤ := by dsimp [p₀]; finiteness
  have prob := ENNReal.toReal_mono fin one
  rw [ENNReal.toReal_add (measure_ne_top _ _) (by dsimp [p₀]; finiteness)] at prob
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,p₀,ENNReal.toReal_ofReal (exp_pos _).le] at prob
  have zero : P.real (F ⁻¹' Wᶜ) = (law μ N N).real Wᶜ :=
    congrArg ENNReal.toReal ((iidColumns_flatten μ N).measure_preimage_equiv Wᶜ)
  have ex : P.real exc≤(law μ N N).real Wᶜ+P.real V :=
    (measureReal_union_le _ _).trans_eq (congrArg (fun z => z+P.real V) zero)
  have budget : (N:ℝ)*(L*exp (-e*N))≤(4/e)*exp (-(e/4)*N) := by
    have ne : (N:ℝ)≤(4/e)*exp ((e/4)*N) := by
      have h := add_one_le_exp ((e/4)*(N:ℝ))
      calc _ = (4/e)*((e/4)*(N:ℝ)) := by field_simp; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
    calc _ ≤ (N:ℝ)*(exp ((e/2)*N)*exp (-e*N)) := by gcongr; apply Nat.floor_le (exp_pos _).le
         _ ≤ ((4/e)*exp ((e/4)*N))*(exp ((e/2)*N)*exp (-e*N)) :=
           mul_le_mul_of_nonneg_right ne (by positivity)
         _ = _ := by rw [mul_assoc,←exp_add,←exp_add]; congr 2; ring
  exact prob.trans (add_le_add ex budget)

end GameUniqueness.DeletedPointCertificates
