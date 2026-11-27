import MatrixGames.EquilibriumCertificates.IndependenceOfBlocks
import MatrixGames.EquilibriumCertificates.PayoffScaleEquivariance

/-! # A sixty-four-observation simulator for an eightfold payoff signal -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.AmplifiedOracle
open MeasureTheory ProbabilityTheory Real Set BlockContrast Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m : ℕ} {A : Fin n → Fin m → ℝ} {c : ℝ≥0}

def raw (t : ℕ) (a : Cell n m) (j : Fin 64) : Index n m := some (64*t+j,a)
private theorem raw_inj (t : ℕ) (a : Cell n m) : Injective (raw t a) := by
  intro j k h
  exact Fin.ext (Nat.add_left_cancel (congrArg Prod.fst (Option.some.inj h)))

def summary (x : Fin 64 → ℝ) : ℝ := ∑ j, (1/8:ℝ)*x j

def replicate (ω : Tape n m) : Tape n m
  | none => ω none
  | some (t,a) => summary (fun j => ω (raw t a j))

theorem measurable_summary : Measurable summary := by unfold summary; fun_prop

theorem measurable_replicate : Measurable (replicate (n:=n) (m:=m)) := by
  apply measurable_pi_lambda; intro i; cases i with
  | none => exact measurable_pi_apply _
  | some z => exact measurable_summary.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

private theorem tuple_law (E : CellLaws A c) (t : ℕ) (a : Cell n m) :
    (law E).map (fun ω j => ω (raw t a j)) = Measure.pi (fun _ : Fin 64 => E.marginal a) := by
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun j => (measurable_pi_apply (raw t a j)).aemeasurable)).mp
    ((independent_coordinates E).precomp (raw_inj t a))
  have eq : (fun j => (law E).map (fun ω => ω (raw t a j))) = (fun _ : Fin 64 => E.marginal a) := by
    funext j; exact marginal_map E (raw t a j)
  exact h.trans (congrArg Measure.pi eq)

private theorem marginal_integrable (E : CellLaws A c) (a : Cell n m) :
    Integrable (fun x : ℝ => x) (E.marginal a) := by
  letI := E.probability a
  have h := E.proxy a
  have int := integrable_pow_of_integrable_exp_mul (by norm_num : (1:ℝ)≠0)
    (h.integrable_exp_mul 1) (h.integrable_exp_mul (-1)) 1
  simp only [pow_one] at int
  have h' := int.add (integrable_const (A a.1 a.2))
  change Integrable (fun x : ℝ => (x-A a.1 a.2)+A a.1 a.2) (E.marginal a) at h'
  simpa only [sub_add_cancel] using h'

private theorem evaluated_mean (E : CellLaws A c) (a : Cell n m) :
    (∫ ω, replicate ω (some (0,a)) ∂law E) = 8*A a.1 a.2 := by
  have ev (j : Fin 64) : (law E).map (fun ω => ω (raw 0 a j))=E.marginal a := marginal_map E _
  have int (j : Fin 64) : Integrable (fun ω : Tape n m => ω (raw 0 a j)) (law E) := by
    have h := marginal_integrable E a
    rw [←ev j] at h
    exact h.comp_measurable (measurable_pi_apply _)
  have mean (j : Fin 64) : (∫ ω,ω (raw 0 a j) ∂law E) = A a.1 a.2 := by
    have h := E.mean a
    rw [←ev j,integral_map (measurable_pi_apply _).aemeasurable (show Measurable (fun z : ℝ => z) from measurable_id).aestronglyMeasurable] at h
    exact h
  change (∫ ω,∑ j : Fin 64,(1/8:ℝ)*ω (raw 0 a j) ∂law E) = _
  rw [integral_finset_sum _ (fun j _ => (int j).const_mul _)]
  simp_rw [integral_const_mul,mean]; simp; ring

private theorem evaluated_proxy (E : CellLaws A c) (a : Cell n m) :
    HasSubgaussianMGF (fun ω => replicate ω (some (0,a))-8*A a.1 a.2) c (law E) := by
  let g := fun x : ℝ => (1/8:ℝ)*(x-A a.1 a.2)
  have ind := ((independent_coordinates E).precomp (raw_inj 0 a)).comp (fun _ => g) (fun _ => by dsimp [g]; fun_prop)
  have hh (j : Fin 64) : HasSubgaussianMGF (fun ω : Tape n m => g (ω (raw 0 a j))) (sqNN (1/8)*c) (law E) := by
    have h : HasSubgaussianMGF g (sqNN (1/8)*c) ((law E).map (fun ω => ω (raw 0 a j))) := by
      rw [marginal_map]; exact scale_mgf (E.proxy a) _
    exact HasSubgaussianMGF.of_map (X:=g) (Y:=fun ω : Tape n m => ω (raw 0 a j)) (measurable_pi_apply _).aemeasurable h
  have all := HasSubgaussianMGF.sum_of_iIndepFun ind (s:=Finset.univ) (fun j _ => hh j)
  have val : (∑ _j : Fin 64, sqNN (1/8)*c)=c := by
    ext; simp [sqNN]; ring
  rw [val] at all
  refine all.congr (Filter.Eventually.of_forall fun ω => ?_)
  change ∑ j : Fin 64, (1/8:ℝ)*(ω (raw 0 a j)-A a.1 a.2) = _-_
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold replicate summary
  push_cast
  ring

/-- Each simulated observation has eight times the true cell payoff and the
same sub-Gaussian variance proxy as a single original observation. -/
def cells (E : CellLaws A c) : CellLaws (scaleBoard 8 A) c where
  marginal a := (law E).map (fun ω => replicate ω (some (0,a)))
  probability a := isProbabilityMeasure_map (measurable_replicate.eval (a:=some (0,a))).aemeasurable
  mean a := by
    exact (integral_map (μ:=law E) (f:=fun z : ℝ => z)
      (measurable_replicate.eval (a:=some (0,a))).aemeasurable measurable_id.aestronglyMeasurable).trans (evaluated_mean E a)
  proxy a := by
    let z := fun ω : Tape n m => replicate ω (some (0,a))
    have zm : Measurable z := measurable_replicate.eval
    let g := fun x : ℝ => x-8*A a.1 a.2
    have h : HasSubgaussianMGF (g ∘ z) c (law E) := evaluated_proxy E a
    change HasSubgaussianMGF g c ((law E).map z)
    constructor
    · intro t
      rw [integrable_map_measure (show Measurable (fun y => exp (t*g y)) by dsimp [g]; fun_prop).aestronglyMeasurable zm.aemeasurable]
      exact h.integrable_exp_mul t
    · intro t
      rw [mgf_map zm.aemeasurable
        (show Measurable (fun y => exp (t*g y)) by dsimp [g]; fun_prop).aestronglyMeasurable]
      exact h.mgf_le t

private def block : Index n m → Finset (Index n m)
  | none => {none}
  | some (t,a) => Finset.univ.image (raw t a)

private theorem block_disjoint : Pairwise (Disjoint on (block (n:=n) (m:=m))) := by
  rintro (_ | ⟨t,a⟩) (_ | ⟨s,b⟩) ne
  · exact (ne rfl).elim
  · simp [block,raw,Finset.disjoint_left]
  · simp [block,raw,Finset.disjoint_left]
  · apply Finset.disjoint_left.mpr
    intro x h k
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp k
    have h1 := congrArg Prod.fst (Option.some.inj eq)
    have h2 := congrArg Prod.snd (Option.some.inj eq)
    change 64*s+j.val=64*t+i.val at h1
    have st : s=t := by omega
    exact ne (congrArg some (Prod.ext st.symm h2.symm))

private def contents (i : Index n m) (x : block i → ℝ) : ℝ := match i with
  | none => x ⟨none,Finset.mem_singleton_self _⟩
  | some (t,a) => summary (fun j => x ⟨raw t a j,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)

private theorem measurable_contents (i : Index n m) : Measurable (contents i) := by
  cases i with
  | none => exact measurable_pi_apply _
  | some z => exact measurable_summary.comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)

theorem replicate_law (E : CellLaws A c) : (law E).map replicate = law (cells E) := by
  have ind := independent_finite_blocks (fun i (ω : Tape n m) => ω i) (fun i => measurable_pi_apply i)
    (independent_coordinates E) block block_disjoint contents measurable_contents
  have marg (i : Index n m) : (law E).map (fun ω => replicate ω i) = distribution (cells E) i := by
    cases i with
    | none => exact marginal_map E none
    | some z =>
      rcases z with ⟨t,a⟩
      have H (s : ℕ) : (law E).map (fun ω => replicate ω (some (s,a))) =
          (Measure.pi (fun _ : Fin 64 => E.marginal a)).map summary := by
        rw [←tuple_law E s a,Measure.map_map measurable_summary (measurable_pi_lambda _ fun j => measurable_pi_apply _)]
        rfl
      exact (H t).trans (H 0).symm
  have hy (i : Index n m) : (fun ω => contents i (fun j => ω (j:Index n m)))=(fun ω => replicate ω i) := by
    cases i <;> rfl
  apply Measure.eq_infinitePi
  intro S B hB
  rw [Measure.map_apply measurable_replicate (MeasurableSet.pi S.countable_toSet hB)]
  have eq : replicate ⁻¹' pi (↑S) B = ⋂ i∈S,(fun ω => replicate ω i) ⁻¹' B i := by ext ω; simp [Set.mem_pi]
  rw [eq]
  have result := ind.measure_inter_preimage_eq_mul S hB
  simp_rw [hy] at result
  refine result.trans (Finset.prod_congr rfl ?_)
  intro i hi; rw [←marg,Measure.map_apply (measurable_replicate.eval) (hB i hi)]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.AmplifiedOracle

