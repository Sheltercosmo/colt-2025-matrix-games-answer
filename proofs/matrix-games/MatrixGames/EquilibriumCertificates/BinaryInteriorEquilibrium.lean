import MatrixGames.EquilibriumCertificates.BinaryCycleClosure
import MatrixGames.EquilibriumCertificates.BinaryMixedGeometry

/-! # Unique completely mixed equilibria and the metric cycle distance -/

namespace GameUniqueness.EquilibriumCertificates.BinaryGame
open Set Metric Real
noncomputable section

/-- A unique exact saddle, assigning positive probability to both actions
of each player. The uniqueness quantifier ranges over all strategy pairs. -/
def uniqueInterior (A : Board) := ∃ x∈Ioo (0:ℝ) 1, ∃ y∈Ioo (0:ℝ) 1,
  Good A 0 (mix x) (mix y) ∧ ∀ p q, Good A 0 p q → p=mix x ∧ q=mix y

theorem uniqueInterior_iff_mixed (A : Board) : uniqueInterior A ↔ mixed A := by
  constructor
  · rintro ⟨x,hx,y,_,_,unique⟩
    apply (no_pure_iff A).mp
    rintro ⟨p,hp,q,_,g⟩
    have eq := congrFun (unique _ _ g).1 0
    simp [mix] at eq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with h|h <;> linarith [hx.1,hx.2]
  · intro m
    let h := interaction A; let x := pNum A/h; let y := qNum A/h
    obtain ⟨hn,px,qy⟩ := mixed_parameters m
    have strict : x∈Ioo (0:ℝ) 1 ∧ y∈Ioo (0:ℝ) 1 := by
      rcases m with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
      · exact ⟨⟨div_pos a (a.trans b),(div_lt_one (a.trans b)).mpr b⟩,
          div_pos c (a.trans b),(div_lt_one (a.trans b)).mpr d⟩
      · have neg := a.trans b
        exact ⟨⟨(lt_div_iff_of_neg neg).mpr (by linarith),(div_lt_iff_of_neg neg).mpr (by linarith)⟩,
          (lt_div_iff_of_neg neg).mpr (by linarith),(div_lt_iff_of_neg neg).mpr (by linarith)⟩
    have ex : h*x=pNum A := mul_div_cancel₀ _ hn
    have ey : h*y=qNum A := mul_div_cancel₀ _ hn
    refine ⟨x,strict.1,y,strict.2,?_,?_⟩
    · apply (valid_iff px.1 px.2 qy.1 qy.2).mpr
      simp [mul_div_cancel₀ _ hn]
    · intro p q good
      have back : restore (A 1 1) h (h*x) (h*y) = A := by rw [ex,ey]; exact restore_board A
      have loc := report_localization (A 1 1) h x y px qy (p:=p) (q:=q) (back.symm ▸ good)
      have wp : 0<edge x*|h| := mul_pos (lt_min strict.1.1 (sub_pos.mpr strict.1.2)) (abs_pos.mpr hn)
      have wq : 0<edge y*|h| := mul_pos (lt_min strict.2.1 (sub_pos.mpr strict.2.2)) (abs_pos.mpr hn)
      have dx : p 0=x := sub_eq_zero.mp (abs_nonpos_iff.mp
        ((le_of_mul_le_mul_left (by simpa using loc.2) wq) : |p 0-x|≤0))
      have dy : q 0=y := sub_eq_zero.mp (abs_nonpos_iff.mp
        ((le_of_mul_le_mul_left (by simpa using loc.1) wp) : |q 0-y|≤0))
      exact ⟨(strategy_coordinates good.1).1.trans (congrArg mix dx),
        (strategy_coordinates good.2.1).1.trans (congrArg mix dy)⟩

theorem distance_to_uniqueInterior (A : Board) :
    Metric.infDist A (closure {B : Board | uniqueInterior B}) = cycleDistance A := by
  simpa only [uniqueInterior_iff_mixed] using distance_to_mixed_closure A

end
end GameUniqueness.EquilibriumCertificates.BinaryGame
