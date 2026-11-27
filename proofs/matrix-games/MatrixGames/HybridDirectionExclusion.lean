import MatrixGames.MinimaxGridEntropy
import MatrixGames.HeavyCoordinateAuxiliaryGain
import MatrixGames.ConditionalGordonComparison
import MatrixGames.MaskedMinimaxGain

/-! Assemble the heavy-coordinate auxiliary margin, Lindeberg replacement,
finite-grid entropy and original iid row concentration. -/
namespace GameUniqueness.HybridGameLimit
open MeasureTheory ProbabilityTheory Filter Real Set Residual GaussianCopy GaussianBridge
  GaussianExclusion ActualSupport ActualDeletion SmoothMinimax GordonGame
open scoped Topology BigOperators NNReal

def AuxiliaryMargin (μ : Measure ℝ) := ∀ {ε : ℝ}, 0<ε → ε≤2 →
  ∃ L K m : ℝ, 0<L ∧ 0<K ∧ 0<m ∧ ∀ᶠ n : ℕ in atTop,
  ∃ Y : Finset (Fin (n+1) → ℝ), 0∈Y ∧ (Y.card:ℝ)≤K^(n+1) ∧
    (∀ y∈Y, energy y≤1 ∧ ∀ k, 0≤y k ∧ y k≤L/sqrt (n+1:ℕ)) ∧
    ∀ H : Finset (Fin (n+1)), (H.card:ℝ)≤((n+1:ℕ):ℝ)^(4/5:ℝ) →
    ∀ (I : Type) [Fintype I] [Nonempty I] (w : I → Fin (n+1) → ℝ),
      (∀ i, (∀ k, 0≤w i k) ∧ energy (w i)=1 ∧ separated n ε (w i)) →
      ∀ ne : Nonempty (↥Y), letI := ne
        m*sqrt (n+1:ℕ) ≤ ∫ z : (Fin (n+1) × ↥H → ℝ) × (Fin (n+1) ⊕ ↥Hᶜ → ℝ),
          finiteMinMax (fun i (j : Y) =>
            dot j.val (fun k => length₂ (fun l : ↥Hᶜ => w i l)*z.2 (.inl k) + ∑ l : ↥H, z.1 (k,l)*w i l) +
            length₂ j.val*dot (fun l : ↥Hᶜ => z.2 (.inr l)) (fun l : ↥Hᶜ => w i l))
            ∂(LightReplacement.law (Fin (n+1) × ↥H) μ).prod (board (Fin (n+1) ⊕ ↥Hᶜ))

private theorem sub_len {N : ℕ} (x v : Fin N → ℝ) : length₂ (x-v)=length₂ (v-x) := by
  simp only [length₂,energy,Pi.sub_apply]
  congr 1; exact Finset.sum_congr rfl (fun k _ => sub_sq_comm _ _)

theorem masked_gain_at (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (third : Integrable (fun t : ℝ => |t|^3) μ) (center : (∫ t : ℝ, t ∂μ)=0)
    (unit : (∫ t : ℝ, t^2 ∂μ)=1) {η ε L K m : ℝ} (he : 0<ε) (hη : ε≤η)
    (hL : 0<L) (hK : 0<K) (hm : 0<m) (main : HeavyAuxiliaryGain.GridGains μ ε L K m) :
    ∀ ρ>0, ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Fin (n+1)), (H.card:ℝ)≤((n+1:ℕ):ℝ)^(4/5:ℝ) →
      (MaskedGain.shell n η H).Nonempty → ∃ G : RawGrid (n+1) (MaskedGain.shell n η H) ρ L,
        (m/2)*sqrt (n+1:ℕ)≤∫ z, G.score z ∂law μ (n+1) (n+1) := by
  classical
  intro ρ hρ
  let r := 2/(K+1)
  have hr : 0<r := by dsimp [r]; positivity
  have kcap : K≤(1+r/2)/(r/2) := by
    have eqn : (1+r/2)/(r/2)=K+2 := by dsimp [r]; field_simp; ring
    linarith
  obtain ⟨B,hB,entropy⟩ := GridBudget.entropy_budget hm hρ hr
  let c := 8*B^2*L^3*((∫ t : ℝ, |t|^3 ∂μ)+(∫ t : ℝ, |t|^3 ∂γ))
  filter_upwards [main,GridBudget.power_budget hm c gaussianScalarCost] with n hY small
  intro H hH sh
  let N := n+1
  let S := MaskedGain.shell n η H
  obtain ⟨Y,y0,yc,ys,main_grid⟩ := hY
  have len (x : Fin N → ℝ) (h : energy x≤1) : length₂ x≤1 := by
    simpa only [length₂,sqrt_one] using sqrt_le_sqrt h
  obtain ⟨W,ws,wc,net⟩ := GaussianGameLimit.coordinate_net S (fun x hx => len x hx.1.2.1.le) hρ
  obtain ⟨x,hx⟩ := sh
  obtain ⟨w,hw,_⟩ := net x hx
  letI : Nonempty W := ⟨⟨w,hw⟩⟩
  letI : Nonempty Y := ⟨⟨0,y0⟩⟩
  let G : RawGrid N S ρ L := {
    I := W, J := Y, rows := inferInstance, cols := inferInstance, rows_ne := inferInstance, cols_ne := inferInstance
    w := fun w => w.val, y := fun y => y.val
    w_unit := fun i => (ws i.2).1.2.1
    y_len := fun j => len _ (ys _ j.2).1
    y_cap := fun j => (ys _ j.2).2
    near := fun u hu => by
      obtain ⟨v,hv,hd⟩ := net u hu
      exact ⟨⟨v,hv⟩,by rwa [sub_len]⟩ }
  refine ⟨G,?_⟩
  have weights (i : W) : (∀ k, 0≤G.w i k) ∧ energy (G.w i)=1 ∧ separated n ε (G.w i) :=
    ⟨(ws i.2).1.1,G.w_unit i,fun Q inst p q =>
      (pow_le_pow_left₀ he.le hη 2).trans ((ws i.2).1.2.2 Q inst p q)⟩
  have a := main_grid H hH W G.w weights (inferInstance : Nonempty Y)
  have b := HybridComparison.masked_comparison μ third center unit (Nat.succ_pos n) H hB hL.le G (fun i => (ws i.2).2)
  have jsize : (Fintype.card G.J:ℝ) ≤ ((1+r/2)/(r/2))^N+1 := by
    change (Fintype.card (↥Y):ℝ) ≤ _
    rw [Fintype.card_coe]
    exact yc.trans ((pow_le_pow_left₀ hK.le kcap _).trans (le_add_of_nonneg_right zero_le_one))
  have budget := entropy (n+1) (Nat.succ_pos n) _ _ (Fintype.card_pos (α := G.I))
    (Fintype.card_pos (α := G.J)) (by simpa [G] using wc) jsize
  have h := a.trans b
  change _ ≤ (∫ z, G.score z ∂law μ (n+1) (n+1)) + gaussianScalarCost + c*((n+1:ℕ):ℝ)^(3/10:ℝ) + _ at h
  linarith only [h,budget,small]

theorem masked_gain_of_auxiliary (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (third : Integrable (fun t : ℝ => |t|^3) μ) (center : (∫ t : ℝ, t ∂μ)=0)
    (unit : (∫ t : ℝ, t^2 ∂μ)=1) (aux : AuxiliaryMargin μ) : MaskedGain.gain μ := by
  classical
  intro η hη
  let ε := min η 2
  have he : 0<ε := lt_min hη (by norm_num)
  have he' : ε≤2 := min_le_right ..
  obtain ⟨L,K,m,hL,hK,hm,main⟩ := aux he he'
  refine ⟨m/2,half_pos hm,L,hL,?_⟩
  exact masked_gain_at μ third center unit he (min_le_left ..) hL hK hm main

theorem unit_exclusion_of_auxiliary (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {b : ℝ≥0} (hb : 0<b)
    (sg : HasSubgaussianMGF id b μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (unit : (∫ t : ℝ, t^2 ∂μ)=1) (aux : AuxiliaryMargin μ) : FeasibleShape.exclusion μ :=
  MaskedGain.exclusion_of_gain μ hb sg h₂ (masked_gain_of_auxiliary μ
    (PayoffLaws.third_of_proxy μ sg) (PayoffLaws.mean_zero μ sym) unit aux)

theorem unit_exclusion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {b : ℝ≥0} (hb : 0<b)
    (sg : HasSubgaussianMGF id b μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (unit : (∫ t : ℝ, t^2 ∂μ)=1) : FeasibleShape.exclusion μ := by
  apply unit_exclusion_of_auxiliary μ sym hb sg h₂ unit
  intro ε he he'
  exact HeavyAuxiliaryGain.finite_gain μ sym
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 h₂)
    (PayoffLaws.mean_zero μ sym) unit sg he he'

end GameUniqueness.HybridGameLimit
