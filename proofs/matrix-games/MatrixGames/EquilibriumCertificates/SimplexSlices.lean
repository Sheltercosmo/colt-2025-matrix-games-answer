import MatrixGames.EquilibriumCertificates.ProjectedConstraints

/-! # Simplex faces with fixed coordinates and their finite game representation -/
namespace GameUniqueness.EquilibriumCertificates.ThinGames
open Set MeasureTheory
open scoped BigOperators
noncomputable section
variable {m n : ℕ}

def slice (k : Fin m) (b : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {q | IsStrategy q ∧ ∀ j<k,q j=b j}

def remainder (k : Fin m) (b : Fin m → ℝ) := ∑ j,if k≤j then b j else 0
def redirect (k i : Fin m) := if k ≤ i then i else k
def vertex (k : Fin m) (b : Fin m → ℝ) (i j : Fin m) :=
  if j<k then b j else if j=redirect k i then remainder k b else 0

def mixture (x : Fin m → Fin m → ℝ) (w : Fin m → ℝ) (j : Fin m) := ∑ i,w i*x i j

theorem convex_slice (k : Fin m) (b : Fin m → ℝ) : Convex ℝ (slice k b) := by
  let V := fun j : Fin m => {q : Fin m → ℝ | q j=b j}
  have eq : slice k b=stdSimplex ℝ (Fin m)∩⋂ j : {j : Fin m // j<k},V j := by
    ext q; simp [slice,V,IsStrategy,stdSimplex]
  rw [eq]
  exact (convex_stdSimplex ..).inter (convex_iInter fun j => convex_hyperplane (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin m => ℝ) j.val).isLinear _)

theorem compact_slice (k : Fin m) (b : Fin m → ℝ) : IsCompact (slice k b) := by
  let V := fun j : Fin m => {q : Fin m → ℝ | q j=b j}
  have eq : slice k b=stdSimplex ℝ (Fin m)∩⋂ j : {j : Fin m // j<k},V j := by
    ext q; simp [slice,V,IsStrategy,stdSimplex]
  rw [eq]
  exact (isCompact_stdSimplex _).inter_right (isClosed_iInter fun j => isClosed_eq (continuous_apply j.val) continuous_const)

theorem split_mass (k : Fin m) (b : Fin m → ℝ) (hb : IsStrategy b) :
    (∑ j,if j<k then b j else 0)+remainder k b=1 := by
  rw [←hb.2, remainder,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl
  intro j _; by_cases lt : j<k <;> simp [lt,not_le.mpr,le_of_not_gt]

theorem remainder_eq {k : Fin m} {q b : Fin m → ℝ} (hb : IsStrategy b) (hq : q∈slice k b) :
    remainder k q=remainder k b := by
  have f : (∑ j,if j<k then q j else 0)=(∑ j,if j<k then b j else 0) := by
    apply Finset.sum_congr rfl; intro j _
    by_cases e : j<k <;> simp [e,hq.2]
  linarith only [split_mass k q hq.1,split_mass k b hb,f]

theorem vertex_in_slice (k i : Fin m) {b : Fin m → ℝ} (hb : IsStrategy b) : vertex k b i∈slice k b := by
  classical
  have rd : k≤redirect k i := by unfold redirect; split <;> simp_all
  have rest : 0≤remainder k b := Finset.sum_nonneg fun _ _ => by split <;> first | apply hb.1 | exact le_rfl
  refine ⟨⟨fun j => by unfold vertex; split_ifs <;> first | apply hb.1 | exact rest | exact le_rfl,?_⟩,
    fun j hj => by simp only [vertex,if_pos hj]⟩
  have eq (j) : vertex k b i j=(if j<k then b j else 0)+(if j=redirect k i then remainder k b else 0) := by
    by_cases h : j<k
    · have ne : j≠redirect k i := fun hj => by subst j; exact (not_lt_of_ge rd) h
      simp [vertex,h,ne]
    · simp [vertex,h]
  simp_rw [eq]; rw [Finset.sum_add_distrib]; simpa using split_mass k b hb

theorem mix_in_slice (k : Fin m) {b w : Fin m → ℝ} (hb : IsStrategy b) (hw : IsStrategy w) :
    mixture (vertex k b) w∈slice k b := by
  have v i := vertex_in_slice k i hb
  refine ⟨⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((v i).1.1 j),?_⟩,?_⟩
  · unfold mixture; rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,fun i => (v i).1.2,mul_one]; exact hw.2
  · intro j lt; unfold mixture; simp_rw [fun i => (v i).2 j lt]
    rw [←Finset.sum_mul,hw.2,one_mul]

theorem slice_representation (k : Fin m) {b q : Fin m → ℝ} (hb : IsStrategy b) (hq : q∈slice k b) :
    ∃ w : Fin m → ℝ, IsStrategy w ∧ mixture (vertex k b) w=q := by
  classical
  let d := remainder k q
  have eq : d=remainder k b := remainder_eq hb hq
  have nn : 0≤d := Finset.sum_nonneg fun _ _ => by split <;> first | apply hq.1.1 | exact le_rfl
  by_cases dz : d=0
  · let w : Fin m → ℝ := Pi.single k (1:ℝ)
    have hw : IsStrategy w := single_mem_stdSimplex ℝ k
    refine ⟨w,hw,?_⟩; funext j
    have mv : mixture (vertex k b) w j=vertex k b k j := by
      simp [mixture,w,Pi.single_apply,ite_mul]
    rw [mv]
    by_cases lt : j<k
    · simp [vertex,lt,hq.2 j lt]
    · have single : q j ≤ d := by
        have a := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => if k ≤ i then q i else 0)
          (fun i _ => by dsimp only; split <;> first | apply hq.1.1 | exact le_rfl) (Finset.mem_univ j)
        simpa only [if_pos (le_of_not_gt lt)] using a
      have qz : q j=0 := le_antisymm (single.trans_eq dz) (hq.1.1 _)
      simp [vertex,lt,←eq,dz,qz]
  · let w (i : Fin m) := (if k ≤ i then q i else 0)/d
    have hw : IsStrategy w := ⟨fun i => div_nonneg (by split <;> first | apply hq.1.1 | exact le_rfl) nn,
      by unfold w; rw [←Finset.sum_div]; exact div_self dz⟩
    refine ⟨w,hw,?_⟩; funext j
    by_cases lt : j<k
    · exact ((mix_in_slice k hb hw).2 j lt).trans (hq.2 j lt).symm
    · have term (i) : w i*vertex k b i j=if i=j then q j else 0 := by
        by_cases ik : k ≤ i
        · simp only [w,if_pos ik,vertex,if_neg lt,redirect,if_pos ik,←eq]
          by_cases ij : i=j
          · subst i; simp [dz]
          · simp [ij,Ne.symm ij]
        · have ij : i≠j := fun h => ik (h ▸ le_of_not_gt lt)
          simp [w,ik,ij]
      unfold mixture; simp_rw [term]; simp

def restrictedBoard (k : Fin m) (b : Fin m → ℝ) (A : Fin n → Fin m → ℝ) (i : Fin n) (l : Fin m) :=
  rowPay A (vertex k b l) i

theorem rowPay_mixture (k : Fin m) (b : Fin m → ℝ) (A : Fin n → Fin m → ℝ) (w : Fin m → ℝ) (i : Fin n) :
    rowPay A (mixture (vertex k b) w) i=rowPay (restrictedBoard k b A) w i := by
  simp only [rowPay,restrictedBoard,mixture,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro _ _; ring

end
end GameUniqueness.EquilibriumCertificates.ThinGames
