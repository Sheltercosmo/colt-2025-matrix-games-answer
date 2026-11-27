import MatrixGames.EquilibriumCertificates.BinaryCycleDistance

/-! # The closure of the completely mixed two-by-two games

Each weak best-response cycle admits an arbitrarily small strict
perturbation obtained by shifting the diagonal and off-diagonal entries
in opposite directions. -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Set Metric Real CommonAnswer
noncomputable section

theorem closure_mixed : closure {A : Board | mixed A} = {A : Board | closedCycle A} := by
  apply Set.Subset.antisymm
  · apply closure_minimal (fun _ h => mixed_closed h)
    change IsClosed ({A : Board | max (A 0 1) (A 1 0)≤min (A 0 0) (A 1 1)} ∪
      {A : Board | max (A 0 0) (A 1 1)≤min (A 0 1) (A 1 0)})
    apply IsClosed.union <;> apply isClosed_le <;> fun_prop
  · intro A ha; rw [Metric.mem_closure_iff]; intro r hr
    have near (w : ℝ) (hw : |w|=r/2) : dist A (diagonalShift A w)<r := by
      apply lt_of_le_of_lt _ (show r/2<r by linarith)
      apply (dist_pi_le_iff (by positivity : 0≤r/2)).mpr
      intro i; apply (dist_pi_le_iff (by positivity : 0≤r/2)).mpr; intro j
      rw [Real.dist_eq]
      unfold diagonalShift; split <;> simp [hw]
    change closedCycle A at ha; unfold closedCycle at ha
    simp only [max_le_iff,le_min_iff] at ha
    rcases ha with ⟨⟨a,b⟩,c,d⟩|⟨⟨a,b⟩,c,d⟩
    · refine ⟨diagonalShift A (r/2),Or.inl ?_,near _ (abs_of_nonneg (by linarith))⟩
      unfold pNum qNum interaction; simp [diagonalShift]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · refine ⟨diagonalShift A (-(r/2)),Or.inr ?_,near _ (by rw [abs_neg,abs_of_nonneg (by linarith)])⟩
      unfold pNum qNum interaction; simp [diagonalShift]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The explicit expression equals the ordinary metric distance to the
closure of boards with no pure saddle. -/
theorem distance_to_mixed_closure (A : Board) :
    Metric.infDist A (closure {B : Board | mixed B}) = cycleDistance A := by
  rw [closure_mixed]
  obtain ⟨B,near,cls⟩ := nearest_closedCycle A
  have non : ({B : Board | closedCycle B}).Nonempty := ⟨B,cls⟩
  have dp := cycleDistance_nonneg A
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem (x:=A) cls).trans ?_
    apply (dist_pi_le_iff dp).mpr; intro i; apply (dist_pi_le_iff dp).mpr; intro j
    rw [Real.dist_eq,abs_sub_comm]; exact near i j
  · apply (Metric.le_infDist non).mpr; intro B hb
    apply distance_le_of_cycle _ hb
    intro i j; rw [← Real.dist_eq,dist_comm]
    exact (dist_pi_le_iff dist_nonneg).mp ((dist_pi_le_iff dist_nonneg).mp le_rfl i) j

end
end GameUniqueness.EquilibriumCertificates.BinaryGame
