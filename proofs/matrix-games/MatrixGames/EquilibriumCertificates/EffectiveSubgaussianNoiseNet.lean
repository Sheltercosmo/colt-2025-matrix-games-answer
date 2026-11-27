import MatrixGames.EquilibriumCertificates.FiniteNoiseApproximation

/-! # An effective Wasserstein net for all centered sub-Gaussian noise laws

For any positive rational scale and accuracy the list is finite and uses
only integer and rational arithmetic. Every member satisfies the original
variance proxy, and every admissible law has an explicit coupling to a
member at the requested mean absolute error.
-/
namespace GameUniqueness.EquilibriumCertificates.NoiseNet
open MeasureTheory ProbabilityTheory Finset NoiseTables RationalNoiseScreen BoundedNoiseBins
open MatrixGames.EquilibriumCertificates.NoiseApproximation
open scoped BigOperators NNReal ENNReal

def clipRadius (η ξ : ℚ) := 1+8*η^2/ξ
def radius (η ξ : ℚ) := 2*clipRadius η ξ
def spatialStep (ξ : ℚ) := ξ/16
def roundingStep (η ξ : ℚ) := η*ξ/(8*(η+2*radius η ξ))
def denominator (η ξ : ℚ) : ℕ :=
  ⌈16*radius η ξ*Fintype.card (Index (radius η ξ) (spatialStep ξ))/ξ⌉₊+1
abbrev Labels (η ξ : ℚ) := Columns (radius η ξ) (spatialStep ξ)
def net (η ξ : ℚ) :=
  candidates (Labels η ξ) (denominator η ξ) (radius η ξ) η (roundingStep η ξ)

private theorem budgets {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) :
    let R := clipRadius η ξ
    let B := radius η ξ
    let a := spatialStep ξ
    let h := roundingStep η ξ
    let J := denominator η ξ
    0<R ∧ 0<B ∧ 0<a ∧ 0<h ∧ 0<J ∧
      2*η^2/R+2*a+2*B*(Fintype.card (Index B a):ℚ)/J+(h+2*(h/η)*B)≤ξ := by
  let R := clipRadius η ξ
  let B := radius η ξ
  let a := spatialStep ξ
  let h := roundingStep η ξ
  let J := denominator η ξ
  let K := (Fintype.card (Index B a):ℚ)
  have rp : 0<R := by dsimp [R,clipRadius]; positivity
  have bp : 0<B := by change 0<2*R; positivity
  have ap : 0<a := by dsimp [a,spatialStep]; positivity
  have hp : 0<h := by change 0<η*ξ/(8*(η+2*B)); positivity
  have jp : 0<J := Nat.succ_pos _
  have jp' : 0<(J:ℚ) := by exact_mod_cast jp
  have clip : 2*η^2/R≤ξ/4 := by
    rw [div_le_iff₀ rp]
    have er : R*ξ=ξ+8*η^2 := by dsimp [R,clipRadius]; rw [add_mul,one_mul,div_mul_cancel₀ _ xp.ne']
    linarith only [er,xp]
  have k : 16*B*K/ξ≤(J:ℚ) := by
    apply (Nat.le_ceil _).trans
    change (⌈16*B*K/ξ⌉₊:ℚ)≤(⌈16*B*K/ξ⌉₊+1:ℕ)
    exact_mod_cast Nat.le_succ _
  have mix : 2*B*K/J≤ξ/8 := by
    rw [div_le_iff₀ jp']; linarith only [(div_le_iff₀ xp).mp k]
  have loc : h+2*(h/η)*B=ξ/8 := by
    change η*ξ/(8*(η+2*B))+2*((η*ξ/(8*(η+2*B)))/η)*B=ξ/8
    field_simp [ep.ne',show η+2*B≠0 by positivity]; ring
  refine ⟨rp,bp,ap,hp,jp,?_⟩
  change 2*η^2/R+2*a+2*B*K/J+(h+2*(h/η)*B)≤ξ
  rw [loc]; dsimp only [a,spatialStep]; linarith

/-- Every member is a centered probability law with the required proxy.
Every such Borel law, including any countably supported or mixed law,
couples to an enumerated member with expected distance at most `ξ`. -/
theorem effective_noise_net {η ξ : ℚ} (ep : 0<η) (xp : 0<ξ) :
    (∀ d∈net η ξ, IsProbabilityMeasure (law (mass d) (output d η)) ∧
      (∫ x : ℝ,x ∂law (mass d) (output d η))=0 ∧
      HasSubgaussianMGF id (BlockContrast.sqNN (η:ℝ)) (law (mass d) (output d η))) ∧
    ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      (∫ x : ℝ,x ∂μ)=0 → HasSubgaussianMGF id (BlockContrast.sqNN (η:ℝ)) μ →
      ∃ d∈net η ξ, CoupledAt μ (law (mass d) (output d η)) (ξ:ℝ) := by
  obtain ⟨rp,bp,ap,hp,jp,budget⟩ := budgets ep xp
  constructor
  · intro d mem
    exact sound bp.le ep hp mem
  intro μ prob mean sg
  letI := prob
  let R := (clipRadius η ξ:ℝ)
  have rpos : 0<R := by change 0<((clipRadius η ξ:ℚ):ℝ); exact_mod_cast rp
  let Y := fun x : ℝ => clip R x-∫ z,clip R z ∂μ
  have my : Measurable Y := by dsimp [Y,clip]; fun_prop
  obtain ⟨sy,zero,bounded,dist⟩ := bounded_approximation sg mean rpos
  have ii : Integrable id μ := by
    simpa using integrable_pow_of_integrable_exp_mul (by norm_num : (1:ℝ)≠0)
      (sg.integrable_exp_mul 1) (sg.integrable_exp_mul (-1)) 1
  have b (x : ℝ) : |Y x|≤(radius η ξ:ℝ) := by simpa [radius,R,Y] using bounded x
  obtain ⟨d,mem,P,pr,fst,snd,finite,cost⟩ := bounded_signal_approximation ii Y my zero bp.le ap ep hp b sy jp
  refine ⟨d,mem,P,pr,fst,snd,finite,?_⟩
  have rd : (∫ w,|w-Y w| ∂μ)≤2*(η:ℝ)^2/R := by simpa only [abs_sub_comm] using dist
  have bu := Rat.cast_le (K:=ℝ) |>.mpr budget
  push_cast at bu
  change (∫ z : ℝ×ℝ,|z.1-z.2| ∂P)≤_
  linarith only [cost,rd,bu]

end GameUniqueness.EquilibriumCertificates.NoiseNet
