import MatrixGames.EquilibriumCertificates.FiniteWeightedSampling
import MatrixGames.EquilibriumCertificates.DualEquilibriumErrorTraces
import MatrixGames.EquilibriumCertificates.FiniteActionSampling

/-! Equal-weight finite environment priors, uniform over reports and history likelihoods. -/
namespace GameUniqueness.EquilibriumCertificates.EnvironmentPrior
open ReportLottery FiniteExperiment MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [Nonempty G] {n m k : ℕ}

open Classical in
def miss (B : Board n m) (x : Report n m) (ε : ℝ) := if ¬Good B ε x.1 x.2 then (1:ℝ) else 0

def signedCount (J n m k : ℕ) := 2*J*((2*k*(n+m)+1)^(n*m+n+m+1)+1)

open Classical in
private theorem weighted_witness (B : I→Board n m) (ℓ : G→I→ℝ) (bd : ∀ g i,0≤ℓ g i ∧ ℓ g i≤1) (ε : ℝ)
    (w : Fin k→I×I) :
    let f := fun (t : G×↥(traces B ε)) (i : I) => if i∈t.2.val then ℓ t.1 i else 0
    ∃ W : Finset (Fin k→ℝ), (∀ s : (G×↥(traces B ε))×Bool,
       (fun i => orient s.2 (f s.1 (w i).1-f s.1 (w i).2))∈W) ∧
      (∀ v∈W, ∀ i, |v i|≤1) ∧ W.card≤signedCount (Fintype.card G) n m k := by
  classical
  dsimp only
  let pick (j : Fin k×Bool) := if j.2 then (w j.1).1 else (w j.1).2
  let B' := fun j => B (pick j)
  let val (p : Finset (Fin k×Bool)) (g : G) (j : Fin k×Bool) := if j∈p then ℓ g (pick j) else 0
  let read (t : (Finset (Fin k×Bool) × G) × Bool) (i : Fin k) :=
    orient t.2 (val t.1.1 t.1.2 (i,true)-val t.1.1 t.1.2 (i,false))
  let W := (((traces B' ε).product (univ : Finset G)).product (univ : Finset Bool)).image read
  refine ⟨W,?_,?_,?_⟩
  · rintro ⟨⟨g,p⟩,s⟩
    obtain ⟨x,hx⟩ := (mem_filter.mp p.property).2
    refine mem_image.mpr ⟨((label B' x ε,g),s),mem_product.mpr ⟨mem_product.mpr
      ⟨trace_mem B' x ε,mem_univ _⟩,mem_univ _⟩,?_⟩
    funext i
    simp [read,val,B',pick,←hx,label]
  · intro v hv i
    obtain ⟨⟨⟨p,g⟩,s⟩,_,rfl⟩ := mem_image.mp hv
    have lim (j : Fin k×Bool) : 0≤val p g j ∧ val p g j≤1 := by
      dsimp [val]; split <;> first | exact bd _ _ | norm_num
    obtain ⟨p1,p2⟩ := lim (i,true)
    obtain ⟨q1,q2⟩ := lim (i,false)
    cases s <;> simp only [read,orient,Bool.false_eq_true,if_false,if_true,abs_neg,abs_le]
      <;> constructor <;> linarith
  · apply card_image_le.trans
    apply (Finset.card_product ((traces B' ε).product (univ : Finset G)) (univ : Finset Bool)).le.trans
    apply (Nat.mul_le_mul_right _ (Finset.card_product (traces B' ε) (univ : Finset G)).le).trans
    simp only [card_univ,Fintype.card_bool]
    have sz := dual_growth B' ε
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at sz
    rw [Nat.mul_comm k 2] at sz
    dsimp [signedCount]
    nlinarith only [Nat.mul_le_mul_right (Fintype.card G) sz]

/-- One list works for every report and every history. Its length depends on
dimensions, error tolerance and the number of histories, independently of the
number of alternatives in the original finite prior. -/
theorem uniform_prior (prior : Lottery I) (B : I→Board n m) (ε : ℝ)
    (ℓ : G→I→ℝ) (bd : ∀ g i,0≤ℓ g i ∧ ℓ g i≤1) {a : ℝ} (ap : 0<a)
    (size : 4≤k*a^2) (tail : 2*(signedCount (Fintype.card G) n m k : ℝ)*exp (-(k:ℝ)*a^2/32)≤1) :
    ∃ z : Fin k→I, ∀ (g : G) (x : Report n m),
      |(∑ j,ℓ g (z j)*miss (B (z j)) x ε)/k - ∑ i,prior.mass i*(ℓ g i*miss (B i) x ε)|≤a := by
  classical
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  let P := PMF.ofFintype (fun i => ENNReal.ofReal (prior.mass i))
    (by rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => prior.nonneg _),prior.total,ENNReal.ofReal_one])
  letI : Nonempty ↥(traces B ε) := ⟨⟨_,trace_mem B (0,0) ε⟩⟩
  let f (t : G×↥(traces B ε)) (i : I) := if i∈t.2.val then ℓ t.1 i else 0
  have iq (t) : (∫ j,f t j ∂P.toMeasure)=∑ i,prior.mass i*f t i := by
    rw [integral_fintype _ Integrable.of_finite]
    apply sum_congr rfl; intro i _
    rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change (ENNReal.ofReal (prior.mass i)).toReal * f t i=_
    rw [ENNReal.toReal_ofReal (prior.nonneg i)]
  obtain ⟨z,hz⟩ := compress_tests P.toMeasure f (weighted_witness B ℓ bd ε) ap size tail
  refine ⟨z,fun g x => ?_⟩
  let t : G×↥(traces B ε) := (g,⟨_,trace_mem B x ε⟩)
  have eq (i : I) : f t i=ℓ g i*miss (B i) x ε := by
    by_cases good : Good (B i) ε x.1 x.2 <;> simp [f,t,label,miss,good]
  have result := hz t
  rw [iq] at result
  simpa only [eq] using result

end
end GameUniqueness.EquilibriumCertificates.EnvironmentPrior
