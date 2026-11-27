import MatrixGames.IndependentBasisTests

/-! A zero-payoff optimal vertex can be recovered from a square basis
after deleting one of the rows of that very basis. -/
namespace GameUniqueness.ZeroValueBasis
open Matrix Finset
open scoped BigOperators Classical

private theorem erasable {I J : Type*} [Fintype J] (e : J ≃ I) (b : I × J → ℝ)
    (inj : Function.Injective (coreMatrix e b).mulVec) :
    ∃ i : J, ∀ b' : I × J → ℝ, (∀ j, b' (e i,j)=0) →
      (∀ k, k≠i → ∀ j, b' (e k,j)=b (e k,j)) → Function.Injective (coreMatrix e b').mulVec := by
  classical
  let M := coreMatrix e b
  let L := LinearEquiv.ofBijective M.mulVecLin ⟨inj,LinearMap.surjective_of_injective inj⟩
  let f := fun i : J => (Pi.single (some i) 1 : Option J → ℝ)
  let a := (Pi.single none 1 : Option J → ℝ)
  have rhs : L a= -∑ i,f i := by
    funext j
    change (M.mulVec a) j=_
    cases j with
    | none => simp [M,a,f,coreMatrix,Matrix.mulVec,dotProduct,Fintype.sum_option,Finset.sum_apply]
    | some j =>
      simp [M,a,f,coreMatrix,Matrix.mulVec,dotProduct,Fintype.sum_option,Finset.sum_apply,Pi.single_apply]
  obtain ⟨i,hcoef⟩ : ∃ i, L.symm (f i) none≠0 := by
    by_contra! h
    have t := congrArg (fun z => L.symm z none) rhs
    simp only [L.symm_apply_apply,map_neg,map_sum,Pi.neg_apply,Finset.sum_apply,h,sum_const_zero,neg_zero] at t
    simp [a] at t
  refine ⟨i,fun b' zero agree => ?_⟩
  let M' := coreMatrix e b'
  change Function.Injective M'.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
  intro y hy
  have yn : y none=0 := by
    have h := congrFun hy (some i)
    simpa [M',coreMatrix,Matrix.mulVec,dotProduct,Fintype.sum_option,zero] using h
  let r := M.mulVec y (some i)
  have eqn : L y=r • f i := by
    funext k
    change M.mulVec y k=r*f i k
    cases k with
    | none =>
      have h := congrFun hy none
      simpa [M',M,coreMatrix,Matrix.mulVec,dotProduct,Fintype.sum_option,f] using h
    | some k =>
      by_cases hi : k=i
      · subst k; simp [f,r]
      · have h := congrFun hy (some k)
        simpa [M',M,coreMatrix,Matrix.mulVec,dotProduct,Fintype.sum_option,f,hi,Ne.symm hi,agree k hi] using h
  have solved := congrArg L.symm eqn
  rw [L.symm_apply_apply,map_smul] at solved
  have value := congrFun solved none
  change y none=r*L.symm (f i) none at value
  have z : r=0 := (mul_eq_zero.mp (value.symm.trans yn)).resolve_right hcoef
  simpa only [z,zero_smul] using solved

/-- At zero value at least one defining row is fresh: replace it with
zeros, and the candidate from the same masks still equals the original
strategy and value. The omitted row belongs to the original tight basis. -/
theorem recover {n : ℕ} {C : Type*} [Fintype C] {A : Fin (n+1) → C → ℝ} {p : Fin (n+1) → ℝ} {q : C → ℝ}
    (hp : RowOptimalAt A 0 p) (hq : IsVertex (ColOptimalAt A 0) q) :
    ∃ I : Finset (Fin (n+1)), I⊆tightRows A 0 q ∧ I.card=(support q).card ∧ ∃ i∈I,
      pack (I,support q) (i.insertNth (α:=fun _ => C → ℝ) 0 (omitRow i A))=(q,0) := by
  classical
  obtain ⟨I,hi,hcard,hinj⟩ := optimal_vertex_square_basis hp hq
  let J := support q
  let e := coreOrder I J hcard
  let b := fun ij : I × J => A ij.1 ij.2
  have transfer (x : Option J → ℝ) (k : Option J) :
      (coreMatrix e b).mulVec x k=(bordered A I J).mulVec x (k.map e) := by
    cases k <;> simp [b,coreMatrix,bordered,Matrix.mulVec,dotProduct,Fintype.sum_option]
  have inj : Function.Injective (coreMatrix e b).mulVec := by
    intro x y eqn
    apply hinj
    funext k
    cases k with
    | none => exact (transfer x none).symm.trans ((congrFun eqn none).trans (transfer y none))
    | some k => simpa using (transfer x (some (e.symm k))).symm.trans
                  ((congrFun eqn _).trans (transfer y (some (e.symm k))))
  obtain ⟨i,keep⟩ := erasable e b inj
  let a : Fin (n+1) := e i
  let A' := a.insertNth (α:=fun _ => C → ℝ) 0 (omitRow a A)
  let b' := fun ij : I × J => A' ij.1 ij.2
  have z (j : J) : b' (e i,j)=0 := by simp [b',A',a,Fin.insertNth_apply_same]
  have agr (k : J) (hk : k≠i) (j : J) : b' (e k,j)=b (e k,j) := by
    have ne : (e k : Fin (n+1))≠a := fun h => hk (e.injective (Subtype.ext h))
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq ne
    change A' (e k) j=A (e k) j
    rw [←hl]; simp [A',omitRow,Fin.insertNth_apply_succAbove]
  let x : Option J → ℝ := fun k => k.elim 0 (fun j => q j)
  have sm (g : C → ℝ) : ∑ j : J, g j*q j=∑ j,g j*q j := by
    calc
      _ = ∑ j∈J,g j*q j := by rw [←sum_attach J,Finset.attach_eq_univ]
      _ = _ := sum_subset (subset_univ J) (fun j _ hj => by
        have zero : q j=0 := le_antisymm (le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)) (hq.1.1.1 j)
        simp [zero])
  have sol : (coreMatrix e b').mulVec x = fun k => k.elim 1 (fun _ => 0) := by
    funext k
    cases k with
    | none =>
      simpa [x,coreMatrix,Matrix.mulVec,dotProduct,Fintype.sum_option,hq.1.1.2] using sm (fun _ => 1)
    | some k =>
      change (∑ j : Option J, coreMatrix e b' (some k) j * x j)=0
      rw [Fintype.sum_option]
      change (-1:ℝ)*0+(∑ j : J, b' (e k,j)*q j)=0
      by_cases h : k=i
      · subst k; simp [z]
      · simp only [agr k h,neg_mul,one_mul,neg_zero,zero_add]
        exact (sm (A (e k))).trans ((mem_filter.mp (hi (e k).property)).2)
  have re := coreCandidate_recovers e b' x (keep b' z agr) sol
  refine ⟨I,hi,hcard,a,(e i).property,?_⟩
  change pack (I,J) A'=(q,0)
  have hc : I.card=J.card := hcard
  simp only [pack,dif_pos hc]
  change (fun j => if hj : j∈J then coreCandidate e b' (some ⟨j,hj⟩) else 0,coreCandidate e b' none)=(q,0)
  rw [re]
  refine Prod.ext ?_ (show x none=0 from rfl)
  funext j
  by_cases h : j∈J
  · simp [h,x]
  · simp only [dif_neg h]
    exact (le_antisymm (le_of_not_gt fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)) (hq.1.1.1 j)).symm

end GameUniqueness.ZeroValueBasis
