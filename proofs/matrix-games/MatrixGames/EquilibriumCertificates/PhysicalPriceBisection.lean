import MatrixGames.EquilibriumCertificates.PhysicalFeasibilityCircuit
import MatrixGames.EquilibriumCertificates.CertifiedPriceBisection
import MatrixGames.EquilibriumCertificates.ImmediateFallbackTable

/-! Certified approximation of the operational finite experiment from its ordered-ring decisions. -/
namespace GameUniqueness.EquilibriumCertificates.OrderedRing
open Behavioral AdaptiveExperiment AdaptiveExperiment.FiniteChannel
open scoped ENNReal
variable {n m : ℕ} {η ξ h r : ℚ}

/-- The algorithm makes one closed-sentence decision per rational bisection step. -/
def priceBracket (solve : Sentence→Bool) (η ξ : ℚ) (W : Finset ℤ) (o : Cell n m→ℚ)
    (h r : ℚ) (N H U : ℕ) (A : Fin n→Fin m→ℚ) (ε α error : ℚ) :=
  bisect (fun c => solve (physicalQuery η ξ W o h r N H U A ε α c))
    (roundsFor 0 U error) (0,U)

/-- The finite optimum lives in this rational interval of width at most the input error.
Strictly cheaper feasible costs suffice on the no branch; attainment is unnecessary. -/
theorem physical_price_bracket (solve : Sentence→Bool) (sound : ∀ S,solve S=true ↔ S.TrueInReal)
    (ep : 0<η) (xp : 0<ξ) (W : Finset ℤ) (o : Cell n m→ℚ) (hp : 0<h) (rp : 0<r)
    (N H U : ℕ) (A : Fin n→Fin m→ℚ) (ε α error : ℚ) (ap : 0≤α) (err : 0<error) :
    let out := priceBracket solve η ξ W o h r N H U A ε α error
    let D := gridEncoder W (fun a => (o a:ℝ)) h r (Rat.cast_pos.mpr rp)
    let V := physicalValue D ep xp (fun i j => (A i j:ℝ)) ε α U H N
    (out.1:ℝ)≤V.toReal ∧ V.toReal≤(out.2:ℝ) ∧ out.2-out.1≤error ∧ V≠⊤ := by
  let D := gridEncoder W (fun a => (o a:ℝ)) h r (Rat.cast_pos.mpr rp)
  let X (i : Fin n) (j : Fin m) := (A i j:ℝ)
  let S := {T : Public (Cell n m) W n m N H // physicalGood T D ep xp ε α}
  let f (T : S) := physicalPrice T.1 D ep xp X ε U
  let V := physicalValue D ep xp X ε α U H N
  let test (q : ℚ) := solve (physicalQuery η ξ W o h r N H U A ε α q)
  have top : V≤(U:ℝ≥0∞) := fallback_bound D ep xp X ε α (Rat.cast_nonneg.mpr ap) U H N
  have fin : V≠⊤ := ne_top_of_le_ne_top (by simp) top
  have yes (q : ℚ) (hq : 0≤q) (_ : q≤U) (b : test q=true) : V.toReal≤q := by
    obtain ⟨T,g,cost⟩ := (physical_feasibility_iff ep xp W o hp rp N H U A ε α q hq).mp ((sound _).mp b)
    exact ENNReal.toReal_le_of_le_ofReal (Rat.cast_nonneg.mpr hq) ((iInf_le f ⟨T,g⟩).trans cost)
  have no (q : ℚ) (hq : 0≤q) (_ : q≤U) (b : test q=false) : (q:ℝ)≤V.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal fin).mp
    apply le_iInf; intro T
    by_contra! low
    have good := (physical_feasibility_iff ep xp W o hp rp N H U A ε α q hq).mpr ⟨T.1,T.2,low.le⟩
    have hit : test q=true := (sound _).mpr good
    simp [b] at hit
  have br := bisect_encloses test (roundsFor 0 U error) (l:=0) (u:=U) (v:=V.toReal)
    ⟨by simpa using ENNReal.toReal_nonneg,by simpa using ENNReal.toReal_mono (by simp) top⟩ yes no
  refine ⟨br.1,br.2,?_,fin⟩
  change (bisect test _ (0,U)).2-(bisect test _ (0,U)).1≤error
  rw [bisect_width]
  exact width_at_rounds 0 U err

/-- Translation of the finite bracket to the original pointwise complexity.
The confidence comparison can have different losses in its two directions. -/
theorem pointwise_interval {T V : ℝ≥0∞} {e l u : ℚ} (ep : 0≤e) (fin : V≠⊤)
    (br : (l:ℝ)≤V.toReal ∧ V.toReal≤(u:ℝ)) (width : u-l≤e)
    (forward : V≤T+ENNReal.ofReal (3*(e:ℝ))) (reverse : T≤V+ENNReal.ofReal (2*(e:ℝ))) :
    let out := (max 0 (l-3*e),u+2*e)
    (out.1:ℝ)≤T.toReal ∧ T.toReal≤(out.2:ℝ) ∧ out.2-out.1≤6*e ∧ T≠⊤ := by
  have ft : T≠⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨fin,ENNReal.ofReal_ne_top⟩) reverse
  have t1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ft,ENNReal.ofReal_ne_top⟩) forward
  have t2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,ENNReal.ofReal_ne_top⟩) reverse
  have ez : 0≤(e:ℝ) := Rat.cast_nonneg.mpr ep
  rw [ENNReal.toReal_add ft ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at t1
  rw [ENNReal.toReal_add fin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at t2
  dsimp only
  push_cast
  exact ⟨max_le ENNReal.toReal_nonneg (by linarith [br.1]),by linarith [br.2],
    by linarith [le_max_right 0 (l-3*e)],ft⟩

end GameUniqueness.EquilibriumCertificates.OrderedRing
