import MatrixGames.RowDeletionExclusion

/-! Diameter of the approximate simplex strategies defined by the retained
rows. Uniform shape for their midpoints converts a common norm estimate into
a Euclidean diameter estimate. -/
namespace GameUniqueness.DeletedFeasibleGeometry
open Real Set Finset MeasureTheory ProbabilityTheory ActualDeletion ActualSupport FeasibleShape
  Residual ValueFromShape RowDeletionExclusion
open scoped Classical Topology symmDiff

/-- The deleted rows are never read in the definition. -/
def feasible {N : ℕ} (A : Flat N N) (T : Finset (Fin N)) (b : ℝ) : Set (Fin N → ℝ) :=
  {w | IsStrategy w ∧ ∀ i∉T, rowPay (readBoard A) w i ≤ b/sqrt N}

theorem feasible_congr {N : ℕ} {A B : Flat N N} {T : Finset (Fin N)} {b : ℝ}
    (agree : ∀ i∉T, ∀ j, A (i,j)=B (i,j)) : feasible A T b=feasible B T b := by
  have h (w : Fin N → ℝ) (i) (hi : i∉T) :
      rowPay (readBoard A) w i=rowPay (readBoard B) w i :=
    Finset.sum_congr rfl fun j _ => congrArg (· * w j) (agree i hi j)
  ext w
  simp only [feasible,mem_setOf_eq]
  constructor <;> rintro ⟨hw,rows⟩ <;> refine ⟨hw,fun i hi => ?_⟩
  · rw [←h w i hi]; exact rows i hi
  · rw [h w i hi]; exact rows i hi

noncomputable def mid {N : ℕ} (x y : Fin N → ℝ) := fun i => (x i+y i)/2

theorem midpoint_feasible {N : ℕ} {A : Flat N N} {T : Finset (Fin N)} {b : ℝ}
    {x y : Fin N → ℝ} (hx : x∈feasible A T b) (hy : y∈feasible A T b) :
    mid x y∈feasible A T b := by
  refine ⟨⟨fun i => div_nonneg (add_nonneg (hx.1.1 i) (hy.1.1 i)) (by norm_num),?_⟩,fun i hi => ?_⟩
  · simp only [mid,←Finset.sum_div,Finset.sum_add_distrib,hx.1.2,hy.1.2]; norm_num
  · have iden : rowPay (readBoard A) (mid x y) i =
        (rowPay (readBoard A) x i+rowPay (readBoard A) y i)/2 := by
      simp only [rowPay,mid,mul_div_assoc',mul_add,←Finset.sum_div,Finset.sum_add_distrib]
    rw [iden]
    linarith only [hx.2 i hi,hy.2 i hi]

theorem close_of_feasible {n : ℕ} {z : Flat (n+1) (n+1)} {T : Finset (Fin (n+1))}
    {b η : ℝ} {r : ℕ} (hb : 0≤b) (he : 0<η) (hr : T.card≤r)
    (good : z∉badAfter n η b r) {w : Fin (n+1) → ℝ} (hw : w∈feasible z T b) :
    Close w η := by
  let N := n+1
  let B : Flat N N := fun ij => if ij.1∈T then 0 else z ij
  have keep (u : Fin N → ℝ) (i) (hi : i∉T) : rowPay (readBoard B) u i=rowPay (readBoard z) u i := by
    simp [rowPay,readBoard,B,hi,N]
  have outside : B∉bad n η b := by
    rintro ⟨u,nn,en,sep,rows⟩
    exact good ⟨u,nn,en,sep,T,hr,fun i hi => (keep u i hi) ▸ rows i⟩
  have hs : 0<sqrt N := sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos n)
  have pass : ColOptimalAt (readBoard B) (b/sqrt N) w := by
    refine ⟨hw.1,fun i => ?_⟩
    by_cases hi : i∈T
    · simpa [rowPay,readBoard,B,hi] using (div_nonneg hb hs.le)
    · rw [keep _ _ hi]; exact hw.2 i hi
  apply recover he outside pass
  apply (div_le_iff₀ hs).mpr
  have v := mul_le_mul_of_nonneg_left (norm_floor w hw.1) hb
  simpa [N,mul_assoc,mul_comm,mul_left_comm] using v

/-- A simplex vector with the positive-half-normal direction has
N times its squared norm close to π. The tolerance is independent of N. -/
theorem energy_of_close (δ : ℝ) (hδ : 0<δ) : ∃ η>0, ∀ N : ℕ, 0<N →
    ∀ w : Fin N → ℝ, Close w η → |N*energy w-π| < δ := by
  let m := 1/sqrt π
  have hm : 0<m := by dsimp [m]; positivity
  have hc : ContinuousAt (fun x : ℝ => (x⁻¹)^2) m := (continuousAt_inv₀ hm.ne').pow 2
  obtain ⟨a,ha,cont⟩ := Metric.continuousAt_iff.mp hc δ hδ
  refine ⟨a/2,half_pos ha,?_⟩
  intro N hn w hw
  obtain ⟨u,P,unit,mass,rfl,idx,gauss,cheap⟩ := hw
  let S := ∑ i, u i
  let x := (∑ i, sqrt N*u i)/N
  have close : |x-m| ≤ a/2 := (StrategyThreshold.mean_error _ _ idx gauss).trans cheap
  have out := cont (show dist x m < a by rw [Real.dist_eq]; linarith)
  have sq := sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have hN : 0<(N:ℝ) := by exact_mod_cast hn
  have hs := sqrt_pos.mpr hN
  have eqx : x = S/sqrt N := by
    dsimp [x,S]
    rw [←Finset.mul_sum]
    field_simp
    nlinarith only [congrArg (fun t : ℝ => t*S) sq]
  have eq : (N:ℝ)*energy (fun j => u j/S)=(x⁻¹)^2 := by
    simp only [energy,div_pow,←Finset.sum_div,unit,eqx,inv_div]
    rw [sq]
    ring
  have eqm : (m⁻¹)^2=π := by simp [m,sq_sqrt pi_pos.le]
  change |(N:ℝ)*energy (fun j => u j/S)-π|<δ
  rw [eq]
  simpa only [Real.dist_eq,eqm] using out

/-- Pairwise squared diameter at the simplex scale N. -/
theorem diameter (δ : ℝ) (hδ : 0<δ) : ∃ η>0, ∀ (n r : ℕ) (z : Flat (n+1) (n+1))
    (T : Finset (Fin (n+1))) (b : ℝ), 0≤b → T.card≤r → z∉badAfter n η b r →
    ∀ x∈feasible z T b, ∀ y∈feasible z T b, ((n+1:ℕ):ℝ)*energy (x-y) < δ := by
  obtain ⟨η,hη,E⟩ := energy_of_close (δ/8) (by positivity)
  refine ⟨η,hη,?_⟩
  intro n r z T b hb hr hz x hx y hy
  let N := n+1
  have H (u) (hu : u∈feasible z T b) :=
    E N (Nat.succ_pos n) u (close_of_feasible hb hη hr hz hu)
  have hx' := (abs_lt.mp (H x hx)).2
  have hy' := (abs_lt.mp (H y hy)).2
  have hm := (abs_lt.mp (H (mid x y) (midpoint_feasible hx hy))).1
  have iden : energy (x-y) + 4*energy (mid x y) = 2*(energy x+energy y) := by
    simp only [energy,mid,Pi.sub_apply,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  nlinarith only [congrArg (fun t : ℝ => N*t) iden,hx',hy',hm]

end GameUniqueness.DeletedFeasibleGeometry
