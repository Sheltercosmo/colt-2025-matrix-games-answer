import MatrixGames.EmpiricalQuadraticTransport

/-! Actual quadratic couplings for the Gaussian exposed direction, common
to all asymptotically sublinear masks, including data-dependent masks. -/
namespace GameUniqueness.GaussianBridge
open MeasureTheory ProbabilityTheory Filter Real Set Finset EmpiricalCoupling Residual
open scoped ENNReal Topology BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem target_lp : MemLp (fun z : ℝ => sqrt 2*max z 0) 2 (gaussianReal 0 1) := by
  have hm : Measurable (fun z : ℝ => max (-z) 0) := measurable_neg.max measurable_const
  have h := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 negative_square.1
  simpa [Function.comp_def] using (h.comp_measurePreserving gaussian_neg).const_mul (sqrt 2)

private theorem raw_transport (P : Measure Ω) [IsProbabilityMeasure P] (G : ℕ → Ω → ℝ)
    (hG : ∀ i, MeasurePreserving (G i) P (gaussianReal 0 1))
    (ind : Pairwise fun i j => IndepFun (G i) (G j) P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ Q : Measure (Fin (n+1) × ℝ), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = uniform n ∧ Q.map Prod.snd = gaussianReal 0 1 ∧
      (∫ z, (sqrt 2*max (-G z.1.val ω) 0 - sqrt 2*max z.2 0)^2 ∂Q) < ε := by
  exact sample_transport P (gaussianReal 0 1) (fun i ω => -G i ω)
    (fun i => gaussian_neg.comp (hG i)) (fun _ _ h => (ind h).comp measurable_neg measurable_neg)
    _ (measurable_const.mul (measurable_id.max measurable_const)) target_lp hε

private theorem distortion (n : ℕ) (V : ℕ → ℝ) (S : Finset ℕ) (hS : S ⊆ range (n+1)) (a : ℝ) :
    (∫ i, ((if i.val ∈ S then 0 else V i.val)/a - sqrt 2*V i.val)^2 ∂uniform n) ≤
    (a⁻¹-sqrt 2)^2*((∑ j ∈ range (n+1), (V j)^2)/(n+1:ℕ))+
    2*((∑ j ∈ S,(V j)^2)/(n+1:ℕ)) := by
  let T := fun j => (V j)^2
  have point (j : ℕ) : ((if j ∈ S then 0 else V j)/a-sqrt 2*V j)^2 ≤
      (a⁻¹-sqrt 2)^2*T j + (if j ∈ S then 2*T j else 0) := by
    by_cases hj : j ∈ S
    · simp only [hj,if_true,zero_div,zero_sub,even_two.neg_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
      exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · simp only [hj,if_false,add_zero,T,div_eq_mul_inv]
      exact le_of_eq (by ring)
  rw [average (fun j => ((if j ∈ S then 0 else V j)/a - sqrt 2*V j)^2)]
  have e : ∑ j ∈ range (n+1), (if j ∈ S then 2*T j else 0) = 2*∑ j ∈ S, T j := by
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hS,Finset.mul_sum]
  exact (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => point i)) (by positivity :
    (0:ℝ) ≤ (n+1:ℕ))).trans_eq (by
    rw [Finset.sum_add_distrib,←Finset.mul_sum,e,add_div]
    ring)

private theorem transport_distortion {n : ℕ} (Q : Measure (Fin (n+1) × ℝ)) [IsProbabilityMeasure Q]
    (pf : Q.map Prod.fst = uniform n) (pg : Q.map Prod.snd = gaussianReal 0 1)
    (U V : Fin (n+1) → ℝ) :
    (∫ z, (U z.1-sqrt 2*max z.2 0)^2 ∂Q) ≤
      2*((∫ i, (U i-V i)^2 ∂uniform n) + (∫ z, (V z.1-sqrt 2*max z.2 0)^2 ∂Q)) := by
  have f : MeasurePreserving Prod.fst Q (uniform n) := ⟨measurable_fst,pf⟩
  have g : MeasurePreserving Prod.snd Q (gaussianReal 0 1) := ⟨measurable_snd,pg⟩
  have lp (a : Fin (n+1) → ℝ) : MemLp a 2 (uniform n) :=
    (memLp_two_iff_integrable_sq (measurable_of_finite a).aestronglyMeasurable).2 Integrable.of_finite
  have L := (lp U).comp_measurePreserving f
  have R := (lp V).comp_measurePreserving f
  have Z := target_lp.comp_measurePreserving g
  have h1 := (L.sub Z).integrable_sq
  have h2 := (L.sub R).integrable_sq
  have h3 := (R.sub Z).integrable_sq
  have hi := integral_mono h1 ((h2.add h3).const_mul 2) (fun z => by
    change (U z.1-sqrt 2*max z.2 0)^2 ≤ 2*((U z.1-V z.1)^2+(V z.1-sqrt 2*max z.2 0)^2)
    nlinarith only [sq_nonneg (U z.1-V z.1-(V z.1-sqrt 2*max z.2 0))])
  rw [integral_const_mul,integral_add' h2 h3] at hi
  have e : (∫ z : Fin (n+1) × ℝ, (U z.1-V z.1)^2 ∂Q) = ∫ i, (U i-V i)^2 ∂uniform n := by
    rw [←pf,integral_map measurable_fst.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  change (∫ z, (U z.1-sqrt 2*max z.2 0)^2 ∂Q) ≤
    2*((∫ z, (U z.1-V z.1)^2 ∂Q)+(∫ z, (V z.1-sqrt 2*max z.2 0)^2 ∂Q)) at hi
  rwa [e] at hi

def masked (g : ℕ → ℝ) (S : Finset ℕ) (n : ℕ) (i : Fin n) : ℝ := if i.val ∈ S then 0 else g i.val

private theorem uniform_masks (F : ℕ → Finset ℕ → Prop) (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n : ℝ)/n) atTop (𝓝 0))
    (h : ∀ S : ℕ → Finset ℕ, (∀ n, S n ⊆ range n) →
      Tendsto (fun n => ((S n).card : ℝ)/n) atTop (𝓝 0) → ∀ᶠ n in atTop, F n (S (n+1))) :
    ∀ᶠ n in atTop, ∀ H ⊆ range (n+1), H.card ≤ r (n+1) → F n H := by
  classical
  let bad := fun n (H : Finset ℕ) => H ⊆ range (n+1) ∧ H.card ≤ r (n+1) ∧ ¬F n H
  let T := fun n => if e : ∃ H, bad n H then e.choose else ∅
  let S : ℕ → Finset ℕ := fun n => Nat.casesOn n ∅ T
  have ht (n : ℕ) : T n ⊆ range (n+1) ∧ (T n).card ≤ r (n+1) := by
    by_cases e : ∃ H, bad n H
    · simpa [T,e] using And.intro e.choose_spec.1 e.choose_spec.2.1
    · simp [T,e]
  have hs (n : ℕ) : S n ⊆ range n ∧ (S n).card ≤ r n := by
    cases n with
    | zero => simp [S]
    | succ n => exact ht n
  have small := squeeze_zero (fun n : ℕ => by positivity : ∀ n : ℕ, 0 ≤ ((S n).card:ℝ)/n)
    (fun n => div_le_div_of_nonneg_right (by exact_mod_cast (hs n).2) (Nat.cast_nonneg _)) hr
  filter_upwards [h S (fun n => (hs n).1) small] with n hn
  intro H hH hc
  by_contra no
  have e : ∃ H, bad n H := ⟨H,hH,hc,no⟩
  exact e.choose_spec.2.2 (by simpa [S,T,e] using hn)

private theorem scaled_mask {n : ℕ} (g : ℕ → ℝ) (S : Finset ℕ) (hS : S ⊆ range n) (i : Fin n) :
    let V := fun j => max (-g j) 0
    let a := sqrt (((∑ j ∈ range n, (V j)^2) - ∑ j ∈ S, (V j)^2)/n)
    sqrt n * exposed (masked g S n) i = (if i.val ∈ S then 0 else V i.val)/a := by
  intro V a
  let z := fun j : ℕ => if j ∈ S then 0 else V j
  have e (j : Fin n) : max (-masked g S n j) 0 = z j.val := by
    by_cases h : j.val ∈ S <;> simp [masked,z,h,V]
  have sum : energy (fun j : Fin n => z j.val) = (∑ j ∈ range n, (V j)^2)-∑ j ∈ S, (V j)^2 := by
    rw [energy,Fin.sum_univ_eq_sum_range (fun j => (z j)^2)]
    have h : ∑ j ∈ range n, (if j ∈ S then (V j)^2 else 0) = ∑ j ∈ S, (V j)^2 := by
      rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hS]
    rw [←h,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ S <;> simp [z,hj]
  have pos : 0 ≤ energy (fun j : Fin n => z j.val) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [exposed,e,length₂]
  change sqrt n*(z i.val/sqrt (energy (fun j : Fin n => z j.val))) = z i.val / a
  dsimp only [a]
  rw [←sum,Real.sqrt_div pos,div_div_eq_mul_div]
  ring

/-- Quadratic convergence of the actual exposed Gaussian direction to
the normalized positive part of a standard Gaussian, uniformly over every
sublinear sequence of deleted coordinates on one sample-path event. -/
theorem masked_transport (P : Measure Ω) [IsProbabilityMeasure P] (G : ℕ → Ω → ℝ)
    (hG : ∀ i, MeasurePreserving (G i) P (gaussianReal 0 1))
    (ind : Pairwise fun i j => IndepFun (G i) (G j) P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ S : ℕ → Finset ℕ, (∀ n, S n ⊆ range n) →
      Tendsto (fun n => ((S n).card : ℝ)/n) atTop (𝓝 0) →
      ∀ᶠ n in atTop, ∃ Q : Measure (Fin (n+1) × ℝ), IsProbabilityMeasure Q ∧
        Q.map Prod.fst = uniform n ∧ Q.map Prod.snd = gaussianReal 0 1 ∧
        cost Q (exposed (masked (fun i => G i ω) (S (n+1)) (n+1))) < ε := by
  let V := fun i ω => max (-G i ω) 0
  let W := fun i ω => (V i ω)^2
  let f := fun x : ℝ => (max (-x) 0)^2
  have mf : Measurable f := (measurable_neg.max measurable_const).pow_const _
  have hi : Integrable (W 0) P := ((hG 0).integrable_comp mf.aestronglyMeasurable).2 negative_square.1
  have hd (i : ℕ) : IdentDistrib (W i) (W 0) P P :=
    (show IdentDistrib (G i) (G 0) P P from ⟨(hG i).measurable.aemeasurable,
      (hG 0).measurable.aemeasurable,(hG i).map_eq.trans (hG 0).map_eq.symm⟩).comp mf
  have hind : Pairwise fun i j => IndepFun (W i) (W j) P := fun _ _ h => (ind h).comp mf mf
  have mean : (∫ ω, W 0 ω ∂P) = 1/2 := by
    change (∫ ω, f (G 0 ω) ∂P) = _
    rw [←integral_map (hG 0).measurable.aemeasurable mf.aestronglyMeasurable,(hG 0).map_eq]
    exact negative_square.2
  have masks := all_sublinear_masks P W (fun _ _ => sq_nonneg _) hi hind hd
  have whole := strong_law_ae_real W hi hind hd
  rw [mean] at whole
  have sample := raw_transport P G hG ind (show 0 < ε/8 by positivity)
  filter_upwards [masks,whole,sample] with ω hmask hwhole hsample
  intro S hS hs
  let tot := fun n : ℕ => (∑ j ∈ range n, W j ω)/n
  let del := fun n : ℕ => (∑ j ∈ S n, W j ω)/n
  let a := fun n : ℕ => sqrt (tot n-del n)
  have lT : Tendsto tot atTop (𝓝 (1/2)) := hwhole
  have lD : Tendsto del atTop (𝓝 0) := hmask S hS hs
  have la : Tendsto a atTop (𝓝 (sqrt (1/2))) := by simpa only [a,sub_zero] using (lT.sub lD).sqrt
  have lc : Tendsto (fun n => ((a n)⁻¹-sqrt 2)^2 * tot n + 2*del n) atTop (𝓝 0) := by
    have l := (((la.inv₀ (by positivity)).sub_const (sqrt 2)).pow 2).mul lT |>.add (lD.const_mul 2)
    simpa only [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one,Real.sqrt_inv,one_div,inv_inv,
      sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero] using l
  have levent := (lc.comp (tendsto_add_atTop_nat 1)).eventually_lt_const (show 0 < ε/8 by positivity)
  filter_upwards [hsample,levent] with n hn he
  obtain ⟨Q,inst,pf,pg,hraw⟩ := hn
  letI := inst
  let U := fun i : Fin (n+1) => sqrt (n+1:ℕ)*exposed (masked (fun j => G j ω) (S (n+1)) (n+1)) i
  let R := fun i : Fin (n+1) => sqrt 2*V i.val ω
  have bound := transport_distortion Q pf pg U R
  have dist := distortion n (fun j => V j ω) (S (n+1)) (hS _) (a (n+1))
  have eu (i : Fin (n+1)) : U i = (if i.val ∈ S (n+1) then 0 else V i.val ω)/a (n+1) := by
    simpa only [U,V,a,tot,del,W,sub_div] using scaled_mask (fun j => G j ω) (S (n+1)) (hS _) i
  have hsmall : (∫ i, (U i-R i)^2 ∂uniform n) < ε/8 := by
    simp_rw [eu]
    exact dist.trans_lt he
  refine ⟨Q,inst,pf,pg,bound.trans_lt ?_⟩
  change (∫ z, (R z.1-sqrt 2*max z.2 0)^2 ∂Q) < ε/8 at hraw
  linarith

/-- The lower bound on squared transport cost defining the bad directions
uses every exact coupling, including sample-dependent choices. -/
def separated (n : ℕ) (ε : ℝ) (x : Fin (n+1) → ℝ) : Prop :=
  ∀ Q : Measure (Fin (n+1) × ℝ), IsProbabilityMeasure Q → Q.map Prod.fst = uniform n →
    Q.map Prod.snd = gaussianReal 0 1 → ε^2 ≤ cost Q x

theorem integrable_cost {n : ℕ} (Q : Measure (Fin (n+1) × ℝ))
    (pf : Q.map Prod.fst = uniform n) (pg : Q.map Prod.snd = gaussianReal 0 1) (u : Fin (n+1) → ℝ) :
    Integrable (fun z : Fin (n+1) × ℝ => (sqrt (n+1:ℕ)*u z.1-sqrt 2*max z.2 0)^2) Q := by
  have f : MeasurePreserving Prod.fst Q (uniform n) := ⟨measurable_fst,pf⟩
  have g : MeasurePreserving Prod.snd Q (gaussianReal 0 1) := ⟨measurable_snd,pg⟩
  have L : MemLp (fun i => sqrt (n+1:ℕ)*u i) 2 (uniform n) :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2 Integrable.of_finite
  exact ((L.comp_measurePreserving f).sub (target_lp.comp_measurePreserving g)).integrable_sq

private theorem penalty_all {n : ℕ} (h x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hu : energy x = 1) :
    -length₂ (fun i => max (-h i) 0)*(1-energy (x-exposed h)/2) ≤ dot h x := by
  let v := fun i => max (-h i) 0
  by_cases hp : 0 < length₂ v
  · exact penalty h x hx hu hp
  · have hz : length₂ v = 0 := le_antisymm (le_of_not_gt hp) (sqrt_nonneg _)
    have he : energy v = 0 := by
      have hs := Real.sq_sqrt (show 0 ≤ energy v from sum_nonneg fun _ _ => sq_nonneg _)
      change length₂ v ^ 2 = energy v at hs
      rw [hz] at hs
      linarith
    change -length₂ v*(1-energy (x-exposed h)/2) ≤ dot h x
    rw [hz,neg_zero,zero_mul]
    apply sum_nonneg
    intro i _
    have hi := (single_le_sum (s := univ) (f := fun j => v j^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans_eq he
    have vi : v i = 0 := by nlinarith [sq_nonneg (v i)]
    exact mul_nonneg (by linarith only [(le_max_left (-h i) 0).trans_eq vi]) (hx i)

/-- One high-probability sample path event simultaneously controls every
bad direction and every deleted mask of sublinear size. A concrete capped
unit witness is produced for every vector of row scores with positive
clipped length. This contains no empirical convergence assumption. -/
theorem masked_box_gap_family (P : Measure Ω) [IsProbabilityMeasure P] (G : ℕ → Ω → ℝ)
    (hG : ∀ i, MeasurePreserving (G i) P (gaussianReal 0 1))
    (ind : Pairwise fun i j => IndepFun (G i) (G j) P)
    {ε : ℝ} (hε : 0 < ε) (R : ℕ → Type*) [∀ n, Fintype (R n)] :
    ∀ᵐ ω ∂P, ∀ S : ℕ → Finset ℕ, (∀ n, S n ⊆ range n) →
      Tendsto (fun n => ((S n).card : ℝ)/n) atTop (𝓝 0) →
      ∀ᶠ n in atTop, let h := masked (fun j => G j ω) (S (n+1)) (n+1)
        ∀ x : Fin (n+1) → ℝ, (∀ i, 0 ≤ x i) → energy x = 1 → separated n ε x →
        ∀ (z : R n → ℝ) (D : ℝ), 0 ≤ D → let b := length₂ (fun i => Shape.clip D (z i))
          0 < b → ∃ y : R n → ℝ, energy y = 1 ∧ (∀ i, 0 ≤ y i ∧ y i ≤ D/b) ∧
            b-length₂ (fun i => max (-h i) 0)*(1-ε^2/8) ≤ dot y z + length₂ y*dot h x := by
  filter_upwards [masked_transport P G hG ind (show 0 < ε^2/4 by positivity)] with ω hω
  intro S hs hsize
  filter_upwards [hω S hs hsize] with n he
  obtain ⟨Q,inst,pf,pg,cheap⟩ := he
  letI := inst
  intro h x hx hu bad z D hD b bh
  have sep := separation_from_coupling (Nat.zero_lt_succ n) Q (fun j => by rw [pf]; exact uniform_point n j)
    (exposed h) x (integrable_cost Q pf pg _) cheap.le (bad Q inst pf pg)
  obtain ⟨y,hy,hcap,ys⟩ := clipped_witness z hD bh
  refine ⟨y,hy,hcap,?_⟩
  have hy' : length₂ y = 1 := by simp [length₂,hy]
  rw [hy',one_mul]
  have p := penalty_all h x hx hu
  change b ≤ dot y z at ys
  nlinarith only [ys,p,mul_nonneg (show 0 ≤ length₂ (fun i => max (-h i) 0) from sqrt_nonneg _)
    (sub_nonneg.mpr sep)]

/-- With a prescribed sublinear cardinality envelope, the dimension
threshold and probability-one event work for all masks in the dimension. -/
theorem all_masks_box_gap (P : Measure Ω) [IsProbabilityMeasure P] (G : ℕ → Ω → ℝ)
    (hG : ∀ i, MeasurePreserving (G i) P (gaussianReal 0 1))
    (ind : Pairwise fun i j => IndepFun (G i) (G j) P)
    (r : ℕ → ℕ) (hr : Tendsto (fun n => (r n : ℝ)/n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (R : ℕ → Type*) [∀ n, Fintype (R n)] :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ H ⊆ range (n+1), H.card ≤ r (n+1) →
      let h := masked (fun j => G j ω) H (n+1)
      ∀ x : Fin (n+1) → ℝ, (∀ i, 0 ≤ x i) → energy x = 1 → separated n ε x →
        ∀ (z : R n → ℝ) (D : ℝ), 0 ≤ D → let b := length₂ (fun i => Shape.clip D (z i))
          0 < b → ∃ y : R n → ℝ, energy y = 1 ∧ (∀ i, 0 ≤ y i ∧ y i ≤ D/b) ∧
            b-length₂ (fun i => max (-h i) 0)*(1-ε^2/8) ≤ dot y z + length₂ y*dot h x := by
  filter_upwards [masked_box_gap_family P G hG ind hε R] with ω hω
  exact uniform_masks _ r hr hω

theorem masked_box_gap (P : Measure Ω) [IsProbabilityMeasure P] (G : ℕ → Ω → ℝ)
    (hG : ∀ i, MeasurePreserving (G i) P (gaussianReal 0 1))
    (ind : Pairwise fun i j => IndepFun (G i) (G j) P)
    {ε : ℝ} (hε : 0 < ε) (R : Type*) [Fintype R] :
    ∀ᵐ ω ∂P, ∀ S : ℕ → Finset ℕ, (∀ n, S n ⊆ range n) →
      Tendsto (fun n => ((S n).card : ℝ)/n) atTop (𝓝 0) →
      ∀ᶠ n in atTop, let h := masked (fun j => G j ω) (S (n+1)) (n+1)
        ∀ x : Fin (n+1) → ℝ, (∀ i, 0 ≤ x i) → energy x = 1 → separated n ε x →
        ∀ (z : R → ℝ) (D : ℝ), 0 ≤ D → let b := length₂ (fun i => Shape.clip D (z i))
          0 < b → ∃ y : R → ℝ, energy y = 1 ∧ (∀ i, 0 ≤ y i ∧ y i ≤ D/b) ∧
            b-length₂ (fun i => max (-h i) 0)*(1-ε^2/8) ≤ dot y z + length₂ y*dot h x :=
  masked_box_gap_family P G hG ind hε (fun _ => R)

/-- The upper penalty scale holds for all masks, without any bound on
their sizes. Deletion can only lower the squared negative-part norm. -/
theorem all_masks_penalty_upper (P : Measure Ω) [IsProbabilityMeasure P] (G : ℕ → Ω → ℝ)
    (hG : ∀ i, MeasurePreserving (G i) P (gaussianReal 0 1))
    (ind : Pairwise fun i j => IndepFun (G i) (G j) P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ H : Finset ℕ,
      length₂ (fun i => max (-masked (fun j => G j ω) H (n+1) i) 0) ≤ (sqrt (1/2)+δ)*sqrt (n+1:ℕ) := by
  let f := fun z : ℝ => (max (-z) 0)^2
  have mf : Measurable f := (measurable_neg.max measurable_const).pow_const _
  have hi := ((hG 0).integrable_comp mf.aestronglyMeasurable).2 negative_square.1
  have hd (i : ℕ) : IdentDistrib (f ∘ G i) (f ∘ G 0) P P :=
    (show IdentDistrib (G i) (G 0) P P from ⟨(hG i).measurable.aemeasurable,
      (hG 0).measurable.aemeasurable,(hG i).map_eq.trans (hG 0).map_eq.symm⟩).comp mf
  have ll := strong_law_ae_real (fun i => f ∘ G i) hi (fun _ _ hij => (ind hij).comp mf mf) hd
  have m : (∫ ω, (f ∘ G 0) ω ∂P) = 1/2 := by
    change (∫ ω, f (G 0 ω) ∂P) = _
    rw [←integral_map (hG 0).measurable.aemeasurable mf.aestronglyMeasurable,(hG 0).map_eq]
    exact negative_square.2
  rw [m] at ll
  filter_upwards [ll] with ω law
  filter_upwards [(law.sqrt.comp (tendsto_add_atTop_nat 1)).eventually_lt_const
    (lt_add_of_pos_right _ hδ)] with n h
  intro H
  let A := ∑ j ∈ range (n+1), f (G j ω)
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 < sqrt (n+1:ℕ) := by positivity
  change sqrt (A/(n+1:ℕ)) < sqrt (1/2)+δ at h
  rw [Real.sqrt_div ha] at h
  apply (Real.sqrt_le_sqrt (show energy (fun i => max (-masked (fun j => G j ω) H (n+1) i) 0) ≤ A from ?_)).trans
    ((div_lt_iff₀ hn).mp h).le
  dsimp only [A]
  rw [←Fin.sum_univ_eq_sum_range (fun j => f (G j ω))]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val ∈ H
  · simp [masked,hi,f,sq_nonneg]
  · simp [masked,hi,f]

/-- A strictly positive sqrt(dimension) margin with a dimension-independent
coordinate cap in the auxiliary optimization. The remaining row condition
is an explicit inequality on the clipped row-score vector. -/
theorem all_masks_margin (P : Measure Ω) [IsProbabilityMeasure P] (G : ℕ → Ω → ℝ)
    (hG : ∀ i, MeasurePreserving (G i) P (gaussianReal 0 1))
    (ind : Pairwise fun i j => IndepFun (G i) (G j) P)
    (r : ℕ → ℕ) (hr : Tendsto (fun n => (r n : ℝ)/n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 2) (R : ℕ → Type*) [∀ n, Fintype (R n)] :
    let k := sqrt (1/2)
    let δ := k*ε^2/64
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ H ⊆ range (n+1), H.card ≤ r (n+1) →
      let h := masked (fun j => G j ω) H (n+1)
      ∀ x : Fin (n+1) → ℝ, (∀ i, 0 ≤ x i) → energy x = 1 → separated n ε x →
      ∀ (z : R n → ℝ) (D : ℝ), 0 ≤ D →
        (k-δ)*sqrt (n+1:ℕ) ≤ length₂ (fun i => Shape.clip D (z i)) →
        ∃ y : R n → ℝ, energy y = 1 ∧ (∀ i, 0 ≤ y i ∧ y i ≤ (D/(k-δ))/sqrt (n+1:ℕ)) ∧
          k*ε^2/16*sqrt (n+1:ℕ) ≤ dot y z + length₂ y*dot h x := by
  intro k δ
  have hk : 0 < k := by dsimp [k]; positivity
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he : ε^2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hε') (by linarith : 0 ≤ 2+ε)]
  have hk' : 0 < k-δ := by
    dsimp [δ]
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr he)]
  have coeff : 0 ≤ 1-ε^2/8 := by linarith
  have diff : k*ε^2/16 ≤ k-δ-(k+δ)*(1-ε^2/8) := by
    have ed : 0 ≤ δ*ε^2 := mul_nonneg hd.le (sq_nonneg _)
    dsimp only [δ] at *
    nlinarith only [ed,mul_nonneg hk.le (sq_nonneg ε)]
  filter_upwards [all_masks_box_gap P G hG ind r hr hε R,all_masks_penalty_upper P G hG ind hd]
    with ω boxes upper
  filter_upwards [boxes,upper] with n hb hu
  intro H hH hc h x hx unit bad z D hD rows
  let b := length₂ (fun i => Shape.clip D (z i))
  have root : 0 < sqrt (n+1:ℕ) := by positivity
  have bp : 0 < b := (mul_pos hk' root).trans_le rows
  obtain ⟨y,hy,ycap,score⟩ := hb H hH hc x hx unit bad z D hD bp
  refine ⟨y,hy,fun i => ⟨(ycap i).1,?_⟩,?_⟩
  · apply (ycap i).2.trans
    rw [div_div]
    exact div_le_div_of_nonneg_left hD (mul_pos hk' root) rows
  · have penalty := mul_le_mul_of_nonneg_right (hu H) coeff
    have ld := mul_le_mul_of_nonneg_right diff root.le
    change b-length₂ (fun i => max (-h i) 0)*(1-ε^2/8) ≤ _ at score
    change length₂ (fun i => max (-h i) 0)*(1-ε^2/8) ≤ (k+δ)*sqrt (n+1:ℕ)*(1-ε^2/8) at penalty
    change (k-δ)*sqrt (n+1:ℕ) ≤ b at rows
    nlinarith only [rows,penalty,score,ld]

end
end GameUniqueness.GaussianBridge
