import MatrixGames.EquilibriumCertificates.ShortSideCalibration

/-! # Uniform probability budgets for an entire sparse sampling stage -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
open MeasureTheory ProbabilityTheory Real Set ThinGames
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]
variable {A : Fin n → Fin m → ℝ} {c : ℝ≥0} (E : CellLaws A c) (hc : 0<c) {r : ℝ} (hr : 0<r)
local notation "b" => ((c:ℝ)/r^2)
local notation "D" => tuned n m b

include hc hr in
theorem integral_bound (base : Rule n m) (k : Fin m) :
    (∫⁻ ω,((badRounds D A r k (actual (run D base) ω)).card:ℝ≥0∞) ∂law E) ≤
      ((D).halfRounds+1:ℕ)*ENNReal.ofReal (1/(100*(m:ℝ))) := by
  have cr : 0<(c:ℝ) := hc
  have bp : 0<b := by positivity
  have mpos : 0<(m:ℝ) := by exact_mod_cast NeZero.pos m
  have nn : (0:ℝ)≤n := Nat.cast_nonneg n
  let W := (∫⁻ ω,((badRounds D A r k (actual (run D base) ω)).card:ℝ≥0∞) ∂law E)
  have B : W ≤ (n*m:ℕ)*(ENNReal.ofReal (1/(1000*(m:ℝ)^3))*ENNReal.ofReal (1+2*c/r^2)) :=
    (expected_bad_count D base E hc hr (warm_pos ..) k).trans (mul_le_mul_left'
      ((tail_sum hr cr _ _).trans (mul_le_mul_right' (tuned_tail n hr cr) _)) _)
  have hh : (n:ℝ)*(1+b)/m≤(D).halfRounds := Nat.le_ceil _
  have hd := (div_le_iff₀ mpos).mp hh
  have cmp : ((n:ℝ)*m)*(1/(1000*(m:ℝ)^3)*(1+2*c/r^2)) ≤ ((D).halfRounds+1:ℕ)*(1/(100*(m:ℝ))) := by
    push_cast
    rw [show 1+2*c/r^2=1+2*b by ring]
    have g : (n:ℝ)*(1+2*b)≤2*((D).halfRounds*m:ℕ) := by push_cast; nlinarith only [hd,nn]
    calc
      _ = (n:ℝ)*(1+2*b)/(1000*(m:ℝ)^2) := by field_simp; ring
      _ ≤ (2*((D).halfRounds*m:ℕ))/(1000*(m:ℝ)^2) := div_le_div_of_nonneg_right g (by positivity)
      _ = ((D).halfRounds:ℝ)*(1/(500*m)) := by push_cast; field_simp; ring
      _ ≤ _ := mul_le_mul (by linarith) (one_div_le_one_div_of_le (by positivity) (by linarith))
        (by positivity) (by positivity)
  refine B.trans ?_
  rw [←Nat.cast_mul] at cmp
  have conv := ENNReal.ofReal_le_ofReal cmp
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg (n*m)),ENNReal.ofReal_mul (show 0≤1/(1000*(m:ℝ)^3) by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg ((D).halfRounds+1)),ENNReal.ofReal_natCast] using conv

include hc hr in
theorem majority_risk (base : Rule n m) (k : Fin m) :
    law E {ω | (D).halfRounds < (badRounds D A r k (actual (run D base) ω)).card} ≤ ENNReal.ofReal (1/(100*(m:ℝ))) := by
  let X ω := ((badRounds D A r k (actual (run D base) ω)).card:ℝ≥0∞)
  have mx : Measurable X := (measurable_of_countable (fun v : ℕ => (v:ℝ≥0∞))).comp
    ((measurable_bad_count D A r k).comp (measurable_actual (run D base)))
  have bd := (mul_meas_ge_le_lintegral (μ:=law E) mx (((D).halfRounds+1:ℕ):ℝ≥0∞)).trans (integral_bound E hc hr base k)
  have le := (ENNReal.mul_le_mul_left (show (((D).halfRounds+1:ℕ):ℝ≥0∞)≠0 by simp)
    (ENNReal.natCast_ne_top _)).mp bd
  exact (measure_mono (μ:=law E) (fun ω h => (show (((D).halfRounds+1:ℕ):ℝ≥0∞)≤X ω by dsimp only [X]; exact_mod_cast (show (D).halfRounds+1≤(badRounds D A r k (actual (run D base) ω)).card from h)))).trans le

def summaryAt (P : Rule n m) (t : ℕ) (h : Past) : Data n m := (ActionPlan.recorded P t h,h.2)

theorem measurable_summary (P : Rule n m) (t : ℕ) : Measurable (summaryAt P t) :=
  (ActionPlan.measurable_recorded P t).prodMk measurable_snd

theorem summary_agrees (P : Rule n m) (ω : Tape n m) (t : ℕ) :
    agrees t (summaryAt P t (atStage P ω t)) (actual P ω) :=
  fun _ hj => ⟨ActionPlan.recorded_at _ _ hj,history_recorded _ _ hj⟩

/-- Each active-correct round provides a row guarantee, while the
median coordinate remains completable whenever most rounds are correct. -/
def stageSound (A : Fin n → Fin m → ℝ) (r : ℝ) (design : Design) (k : Fin m) (x : Data n m) :=
  validUpdate A r k (anchor design k x) (anchor design (k.val+1) x) ∧
  ∀ g : Fin (trials design),g∉badRounds design A r k x → ∀ q∈slice k (anchor design k x),
    sliceValue k (anchor design k x) A-2*r≤baseline A (candidate design k g x) q

include hc hr in
theorem stage_risk (base : Rule n m) (k : Fin m) :
    law E {ω | ¬stageSound A r D k (actual (run D base) ω)} ≤ ENNReal.ofReal (1/(50*(m:ℝ))) := by
  classical
  let Q := run D base
  let O := start D n m k
  let cur (h : Past) := anchor D k (summaryAt Q O h)
  have hm : Measurable cur := (measurable_anchor D k).comp (measurable_summary Q O)
  obtain ⟨S,mS,props⟩ := measurable_protected_rows k A hr.le
  let ix h := S (cur h)
  have mi i : MeasurableSet {h | i∈ix h} := hm (mS i)
  have sz h : (ix h).card≤3*(m+1) := (props (cur h) (anchor_strategy ..)).1
  let F := {ω | ∃ z : Cell n m, z.1∈ix (atStage Q ω O) ∧ ω∈crossed D Q A r k z (D).warmRepeats}
  let G := {ω | (D).halfRounds<(badRounds D A r k (actual Q ω)).card}
  have fb : law E F ≤ (3*(m+1)*m:ℕ)*ENNReal.ofReal (1/(1000*(m:ℝ)^3)) :=
    (protected_risk D Q E hc hr k (D).warmRepeats _ ix mi sz).trans (mul_le_mul_left' (tuned_tail n hr (show 0<(c:ℝ) from hc)) _)
  have subset : {ω | ¬stageSound A r D k (actual Q ω)} ⊆ F∪G := by
    intro ω no; by_contra ng
    let x := actual Q ω
    let a := anchor D k x
    have yea := (props a (anchor_strategy ..)).2
    have eq : cur (atStage Q ω O)=a := anchor_congr D k (summary_agrees Q ω O)
    have safe (g : Fin (trials D)) (i : Fin n) (ins : i∈S a) (j : Fin m) :
        |A i j-empirical D k g x i j|≤r := by
      apply le_of_not_gt; intro big
      have w := populated D base ω k g (i,j)
      have large : r < |empirical D k g x i j-A i j| := by simpa only [abs_sub_comm (empirical D k g x i j)] using big
      apply ng; left
      refine ⟨(i,j),?_,offset D n m g,Nat.add_le_add_left (Nat.mul_le_mul_right _ g.isLt.le) _,?_,?_⟩
      · change i∈S (cur _); rwa [eq]
      · rw [←sample_count]; exact w
      · exact bad_implies_crossing Q ω O _ (i,j) ((warm_pos ..).trans_le w) large
    have one (g : Fin (trials D)) (good : g∉badRounds D A r k x) := yea (empirical D k g x) (safe g)
      (fun i hi j => le_of_not_gt (fun high => good (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(i,j),hi,by rwa [abs_sub_comm]⟩)))
    have small : (badRounds D A r k x).card≤(D).halfRounds := le_of_not_gt (fun h => ng (Or.inr h))
    let y (g : Fin (trials D)) := sliceCol k a (empirical D k g x)
    have inside g : y g∈slice k a := col_member _ (anchor_strategy ..) _
    apply no
    refine ⟨?_,fun g hg => (one g hg).1⟩
    have h := update_of_majority k a A r (D).halfRounds y inside (badRounds D A r k x) small
      (fun g good => ⟨inside _,(one g good).2⟩) _ (central_middle D (fun g => y g k))
    simpa only [anchor,dif_pos k.isLt,nextAnchor] using h
  have rj := (measure_mono (μ:=law E) subset).trans ((measure_union_le _ _).trans (add_le_add fb (majority_risk E hc hr base k)))
  have mp : 0<(m:ℝ) := by exact_mod_cast NeZero.pos m
  have mm : (1:ℝ)≤m := by exact_mod_cast NeZero.pos m
  have cmp : ((3*(m+1)*m:ℕ):ℝ)*(1/(1000*(m:ℝ)^3))+1/(100*(m:ℝ)) ≤ 1/(50*(m:ℝ)) := by
    push_cast
    have lo : 3*((m:ℝ)+1)*m≤6*(m:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right mm mp.le]
    calc
      _ ≤ 6*(m:ℝ)^2*(1/(1000*(m:ℝ)^3))+1/(100*(m:ℝ)) := by gcongr
      _ = (16/1000:ℝ)/m := by field_simp; ring
      _ ≤ (1/50:ℝ)/m := div_le_div_of_nonneg_right (by norm_num) mp.le
      _ = _ := by ring
  refine rj.trans ?_
  simpa only [ENNReal.ofReal_add (show 0≤((3*(m+1)*m:ℕ):ℝ)*(1/(1000*(m:ℝ)^3)) by positivity) (by positivity : 0≤1/(100*(m:ℝ))),
    ENNReal.ofReal_mul (Nat.cast_nonneg (3*(m+1)*m)),ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal cmp

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.ThinSampling
