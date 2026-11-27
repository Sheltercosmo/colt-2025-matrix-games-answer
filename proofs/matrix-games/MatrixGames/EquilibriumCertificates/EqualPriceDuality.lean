import MatrixGames.EquilibriumCertificates.PriorReportDomains
import MatrixGames.EquilibriumCertificates.PaidOraclePriorDuality

/-! Finite priors of fixed length in the dual of the compact all-alternatives experiment. -/
namespace GameUniqueness.EquilibriumCertificates.EnvironmentPrior
open FiniteExperiment FiniteExperiment.PaidOracle OrderedRing ReportLottery MeasureTheory Finset TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
variable {T Θ Q Y O : Type} [Fintype T] [Fintype Q] [Fintype Y] [Nonempty O] [Nonempty Q]
 [TopologicalSpace Q] [DiscreteTopology Q] [TopologicalSpace O] [MeasurableSpace (PaidOracle.Plan Q Y O)]
 [T2Space (PaidOracle.Plan Q Y O)] [PseudoMetrizableSpace (PaidOracle.Plan Q Y O)]
 [CompactSpace (PaidOracle.Plan Q Y O)] [BorelSpace (PaidOracle.Plan Q Y O)]
variable {n m k : ℕ}

structure EqualPrice (T Θ : Type) [Fintype T] (k : ℕ) (U α : ℝ) where
  target : Lottery T
  environments : Fin k→Θ
  multiplier : ℝ
  nonnegative : 0≤multiplier
  cap : multiplier≤U/α

def listPrice (t : T→Q→Lottery (Option Y)) (p : Θ→Q→Lottery (Option Y)) (g : Θ→O→Prop)
    (U : ℝ) (H : ℕ) (α : ℝ) (s : EqualPrice T Θ k U α) :=
  boundedPriorValue (Sum.elim t (fun j => p (s.environments j))) (fun j => g (s.environments j))
    U H s.target.mass (fun _ => s.multiplier/k) - α*s.multiplier

def equalValue (t : T→Q→Lottery (Option Y)) (p : Θ→Q→Lottery (Option Y)) (g : Θ→O→Prop)
    (U : ℝ) (H k : ℕ) (α : ℝ) :=
  ⨆ s : EqualPrice T Θ k U α, ENNReal.ofReal (listPrice t p g U H α s)

/-- Every list, also one with repetitions, is a valid lower bound. -/
theorem list_le_optimal (t : T→Q→Lottery (Option Y)) (p : Θ→Q→Lottery (Option Y)) (g : Θ→O→Prop)
    (gc : ∀ i,IsClosed {o | g i o}) {U α : ℝ} (up : 0≤U) (ap : 0<α) (H : ℕ) (kp : 0<k) :
    equalValue t p g U H k α≤optimal t p g U H α := by
  classical
  apply le_sInf; rintro _ ⟨r,rp,⟨μ,cost,valid⟩,rfl⟩
  apply iSup_le; intro s
  apply ENNReal.ofReal_le_ofReal
  let b := Sum.elim t (fun j => p (s.environments j))
  let G := fun j => g (s.environments j)
  obtain ⟨P,charge⟩ := collapse b G (fun j => gc (s.environments j)) up H μ
  have matchP : ∃ P : Policy Q Y (Stop G) (Stop G) H,
      (∀ j,FiniteExperiment.charge (boundedExperiment b G U) P (.inl j)≤r) ∧
       ∀ j,FiniteExperiment.charge (boundedExperiment b G U) P (.inr j)≤α := by
    exact ⟨P,fun j => (ENNReal.ofReal_le_ofReal_iff rp).mp ((charge (.inl j)).ge.trans (cost j)),
      fun j => (ENNReal.ofReal_le_ofReal_iff ap.le).mp ((charge (.inr j)).ge.trans (valid (s.environments j)))⟩
  have total : (∑ _ : Fin k,s.multiplier/k)=s.multiplier := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp [show (k:ℝ)≠0 by positivity]
  have v := (bounded_prior_duality b G U H rp ap).mp matchP s.target.mass (fun _ => s.multiplier/k)
    s.target.nonneg s.target.total (fun _ => div_nonneg s.nonnegative (Nat.cast_nonneg k)) (total.le.trans s.cap)
  exact sub_le_iff_le_add.mpr (by rwa [total] at v)

private theorem zero_risk {I : Type} [Fintype I] (t : T→Q→Lottery (Option Y))
    (p : I→Q→Lottery (Option Y)) (g : I→O→Prop) (U : ℝ) (H : ℕ) (c : T→ℝ) :
    boundedPriorValue (Sum.elim t p) g U H c (fun _ => 0) ≤0 := by
  classical
  let x : O := Classical.arbitrary O
  have best : ((∑ _ : I,(0:ℝ))-greatestReward g (fun _ => 0))≤0 := by
    rw [←least_report]
    refine (inf'_le (fun s : Profile g => FiniteExperiment.miss s.val (fun _ => 0)) (mem_univ ⟨_,x,rfl⟩)).trans ?_
    simp [FiniteExperiment.miss]
  cases H with
  | zero => rw [boundedPriorValue_zero]; exact (min_le_right ..).trans best
  | succ h => rw [boundedPriorValue_succ]; exact (min_le_left ..).trans ((min_le_right ..).trans best)

theorem optimal_le_list (t : T→Q→Lottery (Option Y)) (p : Θ→Q→Lottery (Option Y)) (B : Θ→Board n m)
    (readout : O→Report n m) (ε : ℝ) (gc : ∀ i,IsClosed {x | correct (B i) ε (readout x)})
    {U α : ℝ} (up : 0≤U) (ap : 0<α) (H : ℕ) {a : ℝ} (prec : 0<a) (size : 4≤k*a^2)
    (tail : 2*(signedCount (Fintype.card (Address Q Y H)) n m k:ℝ)*Real.exp (-(k:ℝ)*a^2/32)≤1) :
    let good := fun i x => correct (B i) ε (readout x)
    optimal t p good U H α ≤ equalValue t p good U H k α + ENNReal.ofReal (Fintype.card (Address Q Y H)*(U/α*a)) := by
  classical
  let g := fun i x => correct (B i) ε (readout x)
  dsimp only
  rw [finite_prior_value t p g gc up ap H]
  apply iSup_le; intro w
  let s := ∑ j,w.risk j
  have sp : 0≤s := sum_nonneg fun i _ => w.risk_nonneg i
  by_cases zero : s=0
  · have all (i) : w.risk i=0 := le_antisymm
      ((single_le_sum (fun j _ => w.risk_nonneg j) (mem_univ i)).trans_eq zero) (w.risk_nonneg i)
    have z := zero_risk t (fun i : w.alternatives => p i.val) (fun i : w.alternatives => g i.val) U H w.cost
    have wle : PaidOracle.price t p g U H α w≤0 := by simpa [PaidOracle.price,show w.risk=(fun _ => 0) from funext all] using z
    rw [ENNReal.ofReal_of_nonpos wle]; exact zero_le _
  · have pos := lt_of_le_of_ne sp (Ne.symm zero)
    let prior : Lottery w.alternatives := ⟨fun i => w.risk i/s,fun i => div_nonneg (w.risk_nonneg i) sp,by
      rw [←sum_div]; exact div_self zero⟩
    obtain ⟨z,compression⟩ := compress_readout (T:=T) readout prior (fun i : w.alternatives => B i.val)
      (fun i : w.alternatives => p i.val) ε H prec size tail
    let v : EqualPrice T Θ k U α := ⟨⟨w.cost,w.cost_nonneg,w.total⟩,fun j => (z j).val,s,sp,w.cap⟩
    have hz := (abs_le.mp (compression t w.cost U s sp)).2
    have cancel (i) : s*prior.mass i=w.risk i := by change s*(w.risk i/s)=_; field_simp
    simp only [cancel] at hz
    have price_le : PaidOracle.price t p g U H α w≤listPrice t p g U H α v + Fintype.card (Address Q Y H)*(U/α*a) := by
      have scale := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w.cap prec.le)
        (Nat.cast_nonneg (Fintype.card (Address Q Y H)) : (0:ℝ)≤_)
      change _ - α*s ≤ _ - α*s + _
      linarith only [hz,scale]
    exact (ENNReal.ofReal_le_ofReal price_le).trans (ENNReal.ofReal_add_le.trans (add_le_add_right
      (le_iSup (fun v : EqualPrice T Θ k U α => ENNReal.ofReal (listPrice t p g U H α v)) v) _))

end
end GameUniqueness.EquilibriumCertificates.EnvironmentPrior
