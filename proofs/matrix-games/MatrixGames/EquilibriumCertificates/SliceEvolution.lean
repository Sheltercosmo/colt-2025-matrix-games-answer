import MatrixGames.EquilibriumCertificates.MeasurableSliceWitnesses

/-! # Accumulation of coordinate certificates across all simplex slices -/
namespace GameUniqueness.EquilibriumCertificates.ThinGames
open Set
open scoped BigOperators
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- The next anchor fixes one further coordinate and has a completion with
small worst-row payoff on the current slice. -/
def validUpdate (A : Fin n → Fin m → ℝ) (a : ℝ) (k : Fin m) (x y : Fin m → ℝ) :=
  y∈slice k x ∧ ∃ z∈feasible (slice k x) A (sliceValue k x A+2*a), z k=y k

/-- The first maximizing strategy and the final column vector suffice.
Errors in the value accumulate once per newly fixed coordinate. -/
theorem complete_slices (A : Fin n → Fin m → ℝ) (a : ℝ) (b : ℕ → Fin m → ℝ) (p : Fin n → ℝ)
    (hp : IsStrategy p) (hs : ∀ k,IsStrategy (b k))
    (update : ∀ k : Fin m,validUpdate A a k (b k.val) (b (k.val+1)))
    (first : ∀ q,IsStrategy q → sliceValue (0:Fin m) (b 0) A-2*a≤baseline A p q) :
    Good A (2*(m+1:ℝ)*a) p (b m) := by
  classical
  let last : Fin m := ⟨m-1,by have := NeZero.pos m; omega⟩
  have feed (k : Fin m) : ∃ z : Fin m → ℝ, IsStrategy z ∧ (∀ j : Fin m,j≤k → z j=b (k.val+1) j) ∧
      ∀ i,rowPay A z i≤sliceValue k (b k.val) A+2*a := by
    obtain ⟨next,z,⟨zold,zval⟩,eq⟩ := update k
    refine ⟨z,zold.1,fun j le => ?_,zval⟩
    rcases le.lt_or_eq with lt|rfl
    · exact (zold.2 j lt).trans (next.2 j lt).symm
    · exact eq
  have step (k : Fin m) (lt : k.val+1<m) :
      sliceValue ⟨k.val+1,lt⟩ (b (k.val+1)) A≤sliceValue k (b k.val) A+2*a := by
    obtain ⟨z,hz,zfix,zval⟩ := feed k
    let j : Fin m := ⟨k.val+1,lt⟩
    have mem : z∈slice j (b (k.val+1)) := ⟨hz,fun l hl => zfix l (show l.val≤k.val by change l.val<k.val+1 at hl; omega)⟩
    have h := row_lower j (hs _) A mem
    let w := sliceRow j (b (k.val+1)) A
    have hw : IsStrategy w := row_strategy .. 
    calc
      _ ≤ baseline A w z := h
      _ ≤ ∑ i,w i*(sliceValue k (b k.val) A+2*a) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (zval i) (hw.1 i)
      _ = _ := by rw [←Finset.sum_mul,hw.2,one_mul]
  let v := sliceValue (0:Fin m) (b 0) A
  have chain (j : ℕ) (lt : j<m) : sliceValue ⟨j,lt⟩ (b j) A ≤ v+2*j*a := by
    induction j with
    | zero => simp [v]
    | succ j ih =>
      have jj : j<m := by omega
      have h := (step ⟨j,jj⟩ lt).trans (add_le_add_right (ih jj) _)
      push_cast; simpa only [Nat.cast_succ] using h.trans_eq (by ring)
  obtain ⟨z,hz,zfix,zval⟩ := feed last
  have top : last.val+1=m := by dsimp [last]; have := NeZero.pos m; omega
  have zeq : z=b m := by funext j; rw [←top]; exact zfix j (show j.val≤last.val by dsimp [last]; have := j.isLt; omega)
  have up (i) : rowPay A (b m) i≤v+2*m*a := by
    have h := (zval i).trans (add_le_add_right (chain last last.isLt) _)
    rw [zeq] at h
    have cn : (last.val:ℝ)+1=m := by exact_mod_cast top
    calc
      _ ≤ _ := h
      _ = v+2*((last.val:ℝ)+1)*a := by ring
      _ = _ := by rw [cn]
  have lowcol (j : Fin m) : v-2*a≤colPay A p j := by
    let q : Fin m → ℝ := Pi.single j 1
    have h := first q (single_mem_stdSimplex ℝ j)
    rw [baseline,expectedPay_comm] at h
    simpa [q,Pi.single_apply,mul_ite] using h
  have l := first (b m) (hs _)
  have u : baseline A p (b m) ≤ v+2*m*a := calc
    _ ≤ ∑ i,p i*(v+2*m*a) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (up i) (hp.1 i)
    _ = _ := by rw [←Finset.sum_mul,hp.2,one_mul]
  change v-2*a≤_ at l
  refine ⟨hp,hs _,fun i => ?_,fun j => ?_⟩
  · nlinarith only [up i,l]
  · nlinarith only [lowcol j,u]

end
end GameUniqueness.EquilibriumCertificates.ThinGames
