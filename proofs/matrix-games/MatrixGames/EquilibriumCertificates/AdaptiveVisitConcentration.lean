import MatrixGames.EquilibriumCertificates.TranscriptLikelihood

/-! # Anytime concentration for a cell in an adaptively queried game

A centered exponential bet is placed only on visits to the selected cell.
Freezing its value on a threshold crossing gives a maximal inequality
conditional on any measurable event in the initial record.
-/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.VisitConcentration
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ}

def visits (P : Rule n m) (O : ℕ) (a : Cell n m) (t : ℕ) (h : Past) : ℕ :=
  ∑ i : Fin t, if P.cell (O+i.val) (pastPrefix (O+i.val) h)=a then 1 else 0

def centeredSum (P : Rule n m) (O : ℕ) (a : Cell n m) (mₐ : ℝ) (t : ℕ) (h : Past) : ℝ :=
  ∑ i : Fin t, if P.cell (O+i.val) (pastPrefix (O+i.val) h)=a then h.2 (O+i.val)-mₐ else 0

private def step (P : Rule n m) (a : Cell n m) (mₐ θ c : ℝ) (t : ℕ) (h : Past) (y : ℝ) :=
  if P.cell t h=a then θ*(y-mₐ)-c*θ^2/2 else 0

private def bet (P : Rule n m) (O : ℕ) (a : Cell n m) (mₐ θ c b : ℝ) : ℕ → Past → ℝ
  | 0,_ => 0
  | u+1,h =>
    let h' := pastPrefix (O+u) h
    let w := bet P O a mₐ θ c b u h'
    if b≤w then w else w+step P a mₐ θ c (O+u) h' (h.2 (O+u))

private theorem bet_m (P : Rule n m) (O : ℕ) (a : Cell n m) (mₐ θ c b : ℝ) (u : ℕ) :
    Measurable (bet P O a mₐ θ c b u) := by
  induction u with
  | zero => exact measurable_const
  | succ u ih =>
    have old := ih.comp (measurable_pastPrefix (O+u))
    apply Measurable.ite (measurableSet_le measurable_const old) old
    apply old.add
    unfold step
    exact Measurable.ite (((P.cell_m _).comp (measurable_pastPrefix _)) (measurableSet_singleton a))
      (measurable_const.mul (((measurable_pi_apply _).comp measurable_snd).sub_const _) |>.sub_const _) measurable_const

private theorem step_bound (P : Rule n m) {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (E : CellLaws A c)
    (a : Cell n m) (θ : ℝ) (t : ℕ) (h : Past) : 
    (∫⁻ y, ENNReal.ofReal (exp (step P a (A a.1 a.2) θ c t h y)) ∂E.marginal (P.cell t h)) ≤ 1 := by
  by_cases eq : P.cell t h=a
  · simp only [step,if_pos eq,eq,if_true]
    have mg := E.proxy a
    have ine := mg.mgf_le θ
    unfold mgf at ine
    change (∫ x,exp (θ*(x-A a.1 a.2)) ∂E.marginal a) ≤ _ at ine
    have hi := mg.integrable_exp_mul θ
    have dec y : exp (θ*(y-A a.1 a.2)-(c:ℝ)*θ^2/2) =
        exp (θ*(y-A a.1 a.2))*exp (-((c:ℝ)*θ^2/2)) := by rw [←exp_add]; rfl
    change (∫⁻ y, ENNReal.ofReal (exp (θ*(y-A a.1 a.2)-(c:ℝ)*θ^2/2)) ∂E.marginal a) ≤ 1
    simp_rw [dec]
    rw [←ofReal_integral_eq_lintegral_ofReal (hi.mul_const _) (ae_of_all _ fun _ => by positivity),integral_mul_const]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ine (exp_pos _).le)).trans_eq ?_
    rw [←exp_add,add_neg_cancel,exp_zero,ENNReal.ofReal_one]
  · letI := E.probability (P.cell t h)
    simp [step,eq]

private theorem old_prefix (u t : ℕ) (h : Past) (hu : u≤t) : pastPrefix u (pastPrefix t h) = pastPrefix u h := by
  refine Prod.ext (by rfl) ?_
  funext i
  by_cases hi : i<u
  · simp [pastPrefix,hi,hi.trans_le hu]
  · simp [pastPrefix,hi]

private theorem root_prefix (O u : ℕ) (P : Rule n m) (ω : Tape n m) (y : ℝ) :
    pastPrefix O (appendObservation (O+u) (atStage P ω (O+u)) y) = atStage P ω O := by
  rw [←old_prefix O (O+u) _ (Nat.le_add_right _ _),pastPrefix_append_stage,stage_prefix P ω (Nat.le_add_right ..)]

private theorem stopped_bound (P : Rule n m) {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (E : CellLaws A c)
    (O : ℕ) (a : Cell n m) (θ b : ℝ) (U : Set Past) (mu : MeasurableSet U) (t : ℕ) :
    let f := fun (s : ℕ) (h : Past) => U.indicator (fun _ => (1:ℝ≥0∞)) (pastPrefix O h) *
        ENNReal.ofReal (exp (bet P O a (A a.1 a.2) θ c b s h))
    (∫⁻ ω,f t (atStage P ω (O+t)) ∂law E) ≤ law E ((fun ω => atStage P ω O) ⁻¹' U) := by
  classical
  let f := fun (s : ℕ) (h : Past) => U.indicator (fun _ => (1:ℝ≥0∞)) (pastPrefix O h) *
        ENNReal.ofReal (exp (bet P O a (A a.1 a.2) θ c b s h))
  have mf s : Measurable (f s) := ((measurable_const.indicator mu).comp (measurable_pastPrefix _)).mul
    ((bet_m _ _ _ _ _ _ _ _).exp.ennreal_ofReal)
  change (∫⁻ ω,f t (atStage P ω (O+t)) ∂law E) ≤ _
  induction t with
  | zero =>
    simp only [f,Nat.add_zero,bet,exp_zero,ENNReal.ofReal_one,mul_one,stage_prefix P _ (le_refl O)]
    have eq : (fun ω => U.indicator (fun _ => (1:ℝ≥0∞)) (atStage P ω O)) =
        ((fun ω => atStage P ω O) ⁻¹' U).indicator 1 := by
      funext ω; by_cases hu : atStage P ω O∈U <;> simp [Set.indicator,hu]
    rw [eq,lintegral_indicator_one (mu.preimage (measurable_atStage P _))]
  | succ t ih =>
    change (∫⁻ ω,f (t+1) (atStage P ω ((O+t)+1)) ∂law E) ≤ _
    rw [stage_lintegral P E (O+t) _ (mf (t+1))]
    have measurableInner : Measurable (fun h : Past => ∫⁻ y, f (t+1) (appendObservation (O+t) h y) ∂E.marginal (P.cell (O+t) h)) := by
      let g (a : Cell n m) (h : Past) := ∫⁻ y, f (t+1) (appendObservation (O+t) h y) ∂E.marginal a
      have mg a : Measurable (g a) := by letI := E.probability a; exact ((mf _).comp (measurable_append _)).lintegral_prod_right'
      exact (measurable_from_prod_countable (f:=fun z : Past×Cell n m => g z.2 z.1) mg).comp
        (measurable_id.prodMk (P.cell_m _))
    rw [lintegral_map measurableInner (measurable_atStage P _)]
    apply le_trans (lintegral_mono fun ω => ?_) ih
    let h := atStage P ω (O+t)
    let w := bet P O a (A a.1 a.2) θ c b t h
    let g := U.indicator (fun _ => (1:ℝ≥0∞)) (atStage P ω O)
    have old : pastPrefix O h = atStage P ω O := stage_prefix P ω (Nat.le_add_right ..)
    have ev y : (appendObservation (O+t) h y).2 (O+t)=y := by simp [appendObservation]
    change (∫⁻ y,f (t+1) (appendObservation (O+t) h y) ∂E.marginal (P.cell (O+t) h)) ≤ f t h
    letI := E.probability (P.cell (O+t) h)
    by_cases stop : b≤w
    · have eq y : f (t+1) (appendObservation (O+t) h y)=g*ENNReal.ofReal (exp w) := by
        simp only [f,bet,pastPrefix_append_stage P ω (O+t),root_prefix O t P ω,h,if_pos stop,g,w]
      simp only [eq,lintegral_const,measure_univ,mul_one]
      simp only [f,old,g,w,le_refl]
    · have eq y : f (t+1) (appendObservation (O+t) h y) =
          (g*ENNReal.ofReal (exp w))*ENNReal.ofReal (exp (step P a (A a.1 a.2) θ c (O+t) h y)) := by
        simp only [f,bet,h,pastPrefix_append_stage P ω (O+t),root_prefix O t P ω,ev,if_neg stop,
          g,w,exp_add,ENNReal.ofReal_mul (exp_pos _).le,mul_assoc]
      have ms : Measurable (fun y => ENNReal.ofReal (exp (step P a (A a.1 a.2) θ c (O+t) h y))) := by
        unfold step; split <;> fun_prop
      simp_rw [eq]
      rw [lintegral_const_mul _ ms]
      refine (mul_le_mul_left' (step_bound P E a θ (O+t) h) _).trans_eq ?_
      change _=f t h
      simp only [f,old,mul_one,g,w]


private theorem visit_path (P : Rule n m) (O : ℕ) (a : Cell n m) (u : ℕ) (ω : Tape n m) :
    visits P O a u (atStage P ω (O+u)) =
      ∑ i : Fin u, if P.cell (O+i.val) (atStage P ω (O+i.val))=a then 1 else 0 := by
  unfold visits
  exact Finset.sum_congr rfl fun i _ => by rw [stage_prefix P ω (Nat.add_le_add_left i.isLt.le O)]

private theorem sum_path (P : Rule n m) (O : ℕ) (a : Cell n m) (mₐ : ℝ) (u : ℕ) (ω : Tape n m) :
    centeredSum P O a mₐ u (atStage P ω (O+u)) =
      ∑ i : Fin u, if P.cell (O+i.val) (atStage P ω (O+i.val))=a then observation P (O+i.val) ω-mₐ else 0 := by
  unfold centeredSum
  apply Finset.sum_congr rfl
  intro i _
  rw [stage_prefix P ω (Nat.add_le_add_left i.isLt.le O)]
  exact if_congr Iff.rfl (congrArg (·-mₐ) (history_recorded P ω (Nat.add_lt_add_left i.isLt O))) rfl

private theorem crossing (P : Rule n m) (O : ℕ) (a : Cell n m) (mₐ θ c b : ℝ) (t : ℕ) (ω : Tape n m)
    (reach : ∃ i≤t, b ≤ θ*centeredSum P O a mₐ i (atStage P ω (O+i)) -
      (c*θ^2/2)*(visits P O a i (atStage P ω (O+i)):ℕ)) :
    b≤bet P O a mₐ θ c b t (atStage P ω (O+t)) := by
  let w (i : ℕ) := bet P O a mₐ θ c b i (atStage P ω (O+i))
  let v (i : ℕ) := θ*centeredSum P O a mₐ i (atStage P ω (O+i)) -
      (c*θ^2/2)*(visits P O a i (atStage P ω (O+i)):ℕ)
  let d (i : ℕ) := step P a mₐ θ c (O+i) (atStage P ω (O+i)) (observation P (O+i) ω)
  have vstep (i : ℕ) : v (i+1)=v i+d i := by
    simp only [v,sum_path,visit_path,Fin.sum_univ_castSucc,Fin.coe_castSucc,Fin.val_last,Nat.cast_add]
    by_cases eq : P.cell (O+i) (atStage P ω (O+i))=a <;> simp [d,step,eq] <;> ring
  have wstep (i : ℕ) : w (i+1) = if b≤w i then w i else w i+d i := by
    have prev := stage_prefix P ω (Nat.le_succ (O+i))
    have read := history_recorded P ω (Nat.lt_succ_self (O+i))
    change (atStage P ω ((O+i)+1)).2 (O+i)=observation P (O+i) ω at read
    simp only [w,bet,show O+(i+1)=(O+i)+1 by omega,prev,read,d]
  have alternatives (i : ℕ) : b≤w i ∨ w i=v i := by
    induction i with
    | zero => right; simp [w,v,bet,visits,centeredSum]
    | succ i ih =>
      rw [wstep]
      by_cases e : b≤w i
      · exact .inl (by simpa [e] using e)
      · exact .inr (by rw [if_neg e,vstep,ih.resolve_left e])
  have persist {i j : ℕ} (le : i≤j) (hit : b≤w i) : b≤w j := by
    induction j,le using Nat.le_induction with
    | base => exact hit
    | succ j _ ih => simpa only [wstep,if_pos ih] using ih
  obtain ⟨i,hi,hit⟩ := reach
  apply persist hi
  exact (alternatives i).elim id (fun eq => eq.symm ▸ hit)

private theorem one_sided (P : Rule n m) {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (E : CellLaws A c)
    (O : ℕ) (a : Cell n m) (θ b : ℝ) (U : Set Past) (mu : MeasurableSet U) (T : ℕ) :
    law E {ω | atStage P ω O ∈ U ∧ ∃ i≤T, b ≤ θ*centeredSum P O a (A a.1 a.2) i (atStage P ω (O+i)) -
      ((c:ℝ)*θ^2/2)*(visits P O a i (atStage P ω (O+i)):ℕ)} ≤
    law E ((fun ω => atStage P ω O) ⁻¹' U)*ENNReal.ofReal (exp (-b)) := by
  classical
  let Z := fun ω : Tape n m => U.indicator (fun _ => (1:ℝ≥0∞)) (atStage P ω O) *
    ENNReal.ofReal (exp (bet P O a (A a.1 a.2) θ c b T (atStage P ω (O+T))))
  have mz : Measurable Z := ((measurable_const.indicator mu).comp (measurable_atStage _ _)).mul
    (((bet_m _ _ _ _ _ _ _ _).comp (measurable_atStage _ _)).exp.ennreal_ofReal)
  have mass : ∫⁻ ω,Z ω ∂law E ≤ law E ((fun ω => atStage P ω O) ⁻¹' U) := by
    simpa only [stage_prefix P _ (Nat.le_add_right O T)] using stopped_bound P E O a θ b U mu T
  have pos : 0<ENNReal.ofReal (exp b) := ENNReal.ofReal_pos.mpr (exp_pos _)
  have mark := (meas_ge_le_lintegral_div mz.aemeasurable pos.ne' ENNReal.ofReal_ne_top).trans
    (ENNReal.div_le_div_right mass _)
  refine (measure_mono ?_).trans (mark.trans_eq ?_)
  · intro ω ⟨old,hit⟩
    change _ ≤ Z ω
    rw [show Z ω=ENNReal.ofReal (exp (bet P O a (A a.1 a.2) θ c b T (atStage P ω (O+T)))) by simp [Z,old]]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (crossing _ _ _ _ _ _ _ _ _ hit))
  · rw [div_eq_mul_inv,exp_neg,ENNReal.ofReal_inv_of_pos (exp_pos _)]

/-- Starting on any measurable prehistory event, the empirical mean of a
cell stays within its band at every visit count beyond `l`, up to any
horizon, except with the displayed probability. -/
theorem anytime_cell (P : Rule n m) {A : Fin n→Fin m→ℝ} {c : ℝ≥0} (E : CellLaws A c) (hc : 0<c)
    (O T l : ℕ) (a : Cell n m) (r : ℝ) (hr : 0<r) (U : Set Past) (mu : MeasurableSet U) :
    law E {ω | atStage P ω O∈U ∧ ∃ i≤T, let h := atStage P ω (O+i)
      l≤visits P O a i h ∧ r*(visits P O a i h:ℕ) < |centeredSum P O a (A a.1 a.2) i h|} ≤
    law E ((fun ω => atStage P ω O) ⁻¹' U)*ENNReal.ofReal (2*exp (-(l:ℝ)*r^2/(2*c))) := by
  let θ := r/(c:ℝ)
  let b := (l:ℝ)*r^2/(2*c)
  let hit (z : ℝ) := {ω : Tape n m | atStage P ω O ∈ U ∧ ∃ i≤T, b ≤
    z*centeredSum P O a (A a.1 a.2) i (atStage P ω (O+i)) -
      ((c:ℝ)*z^2/2)*(visits P O a i (atStage P ω (O+i)):ℕ)}
  have inc : {ω : Tape n m | atStage P ω O∈U ∧ ∃ i≤T, let h := atStage P ω (O+i)
      l≤visits P O a i h ∧ r*(visits P O a i h:ℕ) < |centeredSum P O a (A a.1 a.2) i h|} ⊆ hit θ ∪ hit (-θ) := by
    rintro ω ⟨old,i,hi,sz,large⟩
    have aux {S : ℝ} {N : ℕ} (hh : l≤N) (hs : r*N≤S) : b≤θ*S-((c:ℝ)*θ^2/2)*N := by
      have cc : 0<(c:ℝ) := hc
      have p : (0:ℝ)<θ := div_pos hr cc
      have a₁ := mul_le_mul_of_nonneg_left hs hr.le
      have a₂ := mul_le_mul_of_nonneg_left (show (l:ℝ)≤N by exact_mod_cast hh) (sq_nonneg r)
      have id' : θ*S-((c:ℝ)*θ^2/2)*N=(2*r*S-r^2*N)/(2*c) := by dsimp [θ]; field_simp; ring
      rw [id']
      apply (div_le_div_iff_of_pos_right (by positivity : 0<2*(c:ℝ))).mpr
      nlinarith only [a₁,a₂]
    rcases lt_abs.mp large with hp|hn
    · exact Or.inl ⟨old,i,hi,aux sz hp.le⟩
    · exact Or.inr ⟨old,i,hi,by simpa [neg_mul,mul_neg] using aux sz (le_of_lt (by linarith : r*_ < -_))⟩
  refine (measure_mono inc).trans ((measure_union_le _ _).trans ((add_le_add
    (one_sided P E O a θ b U mu T) (one_sided P E O a (-θ) b U mu T)).trans_eq ?_))
  rw [←mul_add,←ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  congr 2
  dsimp [b]
  have eq : -(↑l*r^2/(2*(c:ℝ)))=-(l:ℝ)*r^2/(2*c) := by ring
  rw [eq]
  ring

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.VisitConcentration
