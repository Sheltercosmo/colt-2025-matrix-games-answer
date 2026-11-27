import MatrixGames.EquilibriumCertificates.MeasurableCubeCertificates
import MatrixGames.EquilibriumCertificates.SharedDesignPilot

/-! # Selecting an affordable empirical design on a countable grid

The grid resolution is a fraction of the target normalized margin. A
witness is fixed once for each grid point, including ties. Transport from
a nearby matrix halves strict margins at worst and multiplies squared
normalized weights by at most four.
-/

open EquilibriumCertificates
namespace GameUniqueness.EquilibriumCertificates.DiscoveryGate
open AdaptiveExperiment CommonAnswer SharpPilot MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n m : ℕ}
abbrev MatrixData (n m : ℕ) := Fin n→Fin m→ℝ

def norm₁ (d : Cell n m→ℝ) := ∑ a, |d a|
def mass {A : MatrixData n m} {ε : ℝ} (x : StrictAnswer A ε) :=
  ∑ j,norm₁ (normalizedDeviation x j)^2

theorem precision_mass {A : MatrixData n m} {ε : ℝ} (x : StrictAnswer A ε) (η : ℝ) :
    precision η x = ENNReal.ofReal (η^2*mass x/4) := precision_normalized_deviations η x

theorem shift_bound (d : Cell n m→ℝ) {A B : MatrixData n m} {r : ℝ} (cube : CommonAnswer.cube A r B) :
    |shift d A B| ≤ norm₁ d * r := by
  have eq : shift d A B = ∑ a,d a*(B a.1 a.2-A a.1 a.2) := by simp [shift,deviationGain,Function.uncurry,mul_sub,Finset.sum_sub_distrib]
  rw [eq,norm₁,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun a _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cube _ _) (abs_nonneg _)

theorem cube_chain {A B C : MatrixData n m} {u v : ℝ} (h : cube A u B) (g : cube B v C) :
    cube A (u+v) C := by
  intro i j
  calc
    _ ≤ |C i j-B i j|+|B i j-A i j| := abs_sub_le _ _ _
    _ ≤ _ := by linarith [h i j,g i j]

theorem cube_reverse {A B : MatrixData n m} {r : ℝ} (h : cube A r B) : cube B r A :=
  fun i j => by simpa [abs_sub_comm] using h i j

def center (τ : ℝ) (B : MatrixData n m) := decode (τ/16) (code (τ/16) B)

theorem center_close {τ : ℝ} (hp : 0<τ) {A B : MatrixData n m} (h : cube B (τ/8) A) :
    cube (center τ B) (τ/4) A := by
  have sg := cube_chain (grid_error B (show 0<τ/16 by positivity)) h
  exact fun i j => (sg i j).trans (by linarith)

def affordable (ε τ : ℝ) (A : MatrixData n m) := ∃ x : StrictAnswer A ε, mass x*τ^2≤1

def enabled (ε τ : ℝ) (B : MatrixData n m) := affordable ε τ (center τ B)

private def pick [NeZero n] [NeZero m] (ε : ℝ) (he : 0<ε) (τ : ℝ) (z : Grid n m) :
    StrictAnswer (decode (τ/16) z) ε := by
  classical
  exact if yes : affordable ε τ (decode (τ/16) z) then yes.choose else selectedStrict _ he

def witness [NeZero n] [NeZero m] (ε : ℝ) (he : 0<ε) (τ : ℝ) (B : MatrixData n m) :
    StrictAnswer (center τ B) ε := pick ε he τ (code (τ/16) B)

def answer [NeZero n] [NeZero m] (ε : ℝ) (he : 0<ε) (τ : ℝ) (B : MatrixData n m) : Answer n m :=
  ((witness ε he τ B).p,(witness ε he τ B).q)

def vector [NeZero n] [NeZero m] (ε : ℝ) (he : 0<ε) (τ : ℝ) (B : MatrixData n m) (j : Fin n ⊕ Fin m) : Cell n m→ℝ := by
  classical
  exact if enabled ε τ B then normalizedDeviation (witness ε he τ B) j else 0

theorem enabled_m (ε τ : ℝ) : MeasurableSet {B : MatrixData n m | enabled ε τ B} :=
  (code_measurable _) (Set.to_countable {z : Grid n m | affordable ε τ (decode (τ/16) z)}).measurableSet

theorem center_m (τ : ℝ) : Measurable (center (n:=n) (m:=m) τ) :=
  (measurable_of_countable (decode (τ/16))).comp (code_measurable _)

theorem answer_m [NeZero n] [NeZero m] (ε : ℝ) (he : 0<ε) (τ : ℝ) :
    Measurable (answer (n:=n) (m:=m) ε he τ) :=
  (measurable_of_countable (fun z : Grid n m => ((pick ε he τ z).p,(pick ε he τ z).q))).comp (code_measurable _)

theorem vector_m [NeZero n] [NeZero m] (ε : ℝ) (he : 0<ε) (τ : ℝ) :
    Measurable (vector (n:=n) (m:=m) ε he τ) := by
  classical
  let f (z : Grid n m) (j : Fin n⊕Fin m) : Cell n m→ℝ :=
    if affordable ε τ (decode (τ/16) z) then normalizedDeviation (pick ε he τ z) j else 0
  exact (measurable_of_countable f).comp (code_measurable _)

theorem witness_mass [NeZero n] [NeZero m] {ε τ : ℝ} (he : 0<ε) {B : MatrixData n m}
    (yes : enabled ε τ B) : mass (witness ε he τ B)*τ^2 ≤1 := by
  classical
  change affordable ε τ (decode (τ/16) (code (τ/16) B)) at yes
  simp only [witness,pick,dif_pos yes]
  exact yes.choose_spec

theorem vector_mass [NeZero n] [NeZero m] (ε : ℝ) (he : 0<ε) {τ : ℝ} (hp : 0<τ) (B : MatrixData n m) :
    ∑ j,norm₁ (vector ε he τ B j)^2 ≤ 1/τ^2 := by
  classical
  by_cases yes : enabled ε τ B
  · simpa only [vector,if_pos yes,mass] using (le_div_iff₀ (sq_pos_of_pos hp)).mpr (witness_mass he yes)
  · simp [vector,yes,norm₁]; positivity

private theorem one_norm {A : MatrixData n m} {ε : ℝ} (x : StrictAnswer A ε) (j : Fin n⊕Fin m)
    {a : ℝ} (h : mass x*a^2≤1) : norm₁ (normalizedDeviation x j)*a ≤1 := by
  have low := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => norm₁ (normalizedDeviation x i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have sq := (mul_le_mul_of_nonneg_right low (sq_nonneg a)).trans h
  dsimp only at sq
  nlinarith only [sq,sq_nonneg (norm₁ (normalizedDeviation x j)*a-1)]

theorem true_drift [NeZero n] [NeZero m] {ε τ : ℝ} (he : 0<ε) (hp : 0<τ) {A B : MatrixData n m}
    (h : cube B (τ/8) A) (j : Fin n⊕Fin m) :
    |shift (vector ε he τ B j) (center τ B) A|≤1/4 := by
  classical
  by_cases yes : enabled ε τ B
  · rw [vector,if_pos yes]
    have small := one_norm _ j (witness_mass he yes)
    have u := shift_bound (normalizedDeviation (witness ε he τ B) j) (center_close hp h)
    linarith
  · simp [vector,yes,shift,deviationGain]


private def raw (x : Answer n m) : Fin n⊕Fin m → Cell n m→ℝ
  | .inl i => rowDeviation x.1 x.2 i
  | .inr j => colDeviation x.1 x.2 j

private def active (x : Answer n m) : Fin n⊕Fin m → Prop
  | .inl i => x.1 i<1
  | .inr j => x.2 j<1

private def slack (A : MatrixData n m) (ε : ℝ) (x : Answer n m) (d : Fin n⊕Fin m) :=
  ε-deviationGain (raw x d) (Function.uncurry A)

private theorem row_slack (A : MatrixData n m) (ε : ℝ) (x : Answer n m) (i : Fin n) :
    slack A ε x (.inl i)=rowSlack A ε x.1 x.2 i := by
  rw [slack,raw,rowDeviation_gain,rowSlack]; ring

private theorem col_slack (A : MatrixData n m) (ε : ℝ) (x : Answer n m) (j : Fin m) :
    slack A ε x (.inr j)=colSlack A ε x.1 x.2 j := by
  rw [slack,raw,colDeviation_gain,colSlack]; ring

private theorem slack_pos {A : MatrixData n m} {ε : ℝ} (x : StrictAnswer A ε) (j : Fin n⊕Fin m)
    (a : active (x.p,x.q) j) : 0<slack A ε (x.p,x.q) j := by
  rcases j with i|j
  · exact (row_slack A ε _ i).symm ▸ x.rowStrict i a
  · exact (col_slack A ε _ j).symm ▸ x.colStrict j a

private theorem norm_zero {A : MatrixData n m} {ε : ℝ} (x : StrictAnswer A ε) (j : Fin n⊕Fin m)
    (no : ¬active (x.p,x.q) j) : norm₁ (normalizedDeviation x j) = 0 := by
  rcases j with i|j
  · change ¬x.p i<1 at no
    simp [norm₁,normalizedDeviation,rowScale,no]
  · change ¬x.q j<1 at no
    simp [norm₁,normalizedDeviation,colScale,no]

private theorem norm_formula {A : MatrixData n m} {ε : ℝ} (x : StrictAnswer A ε) (d : Fin n⊕Fin m)
    (yes : active (x.p,x.q) d) :
    norm₁ (normalizedDeviation x d) = norm₁ (raw (x.p,x.q) d)/slack A ε (x.p,x.q) d := by
  rcases d with i|j
  · change x.p i<1 at yes
    simp only [norm₁,normalizedDeviation,rowScale,if_pos yes,abs_mul,←mul_sum,raw,row_slack]
    rw [abs_of_pos (one_div_pos.mpr (x.rowStrict i yes))]; ring
  · change x.q j<1 at yes
    simp only [norm₁,normalizedDeviation,colScale,if_pos yes,abs_mul,←mul_sum,raw,col_slack]
    rw [abs_of_pos (one_div_pos.mpr (x.colStrict j yes))]; ring

/-- If one strict recommendation is affordable at the true board, the
rounded pilot passes the test. Boundary points of either simplex are allowed. -/
theorem activation {A B : MatrixData n m} {ε τ : ℝ} (hp : 0<τ) (x : StrictAnswer A ε)
    (budget : mass x*(2*τ)^2≤1) (near : cube B (τ/8) A) : enabled ε τ B := by
  let C := center τ B
  let p : Answer n m := (x.p,x.q)
  have cl : cube A (τ/4) C := cube_reverse (center_close hp near)
  have margin (j : Fin n⊕Fin m) (ha : active p j) : slack A ε p j/2 ≤ slack C ε p j := by
    have s := slack_pos x j ha
    have b := one_norm x j budget
    rw [norm_formula x j ha] at b
    change norm₁ (raw p j)/slack A ε p j*(2*τ)≤1 at b
    rw [div_mul_eq_mul_div,div_le_one s] at b
    have gain := (le_abs_self _).trans (shift_bound (raw p j) cl)
    change deviationGain (raw p j) (Function.uncurry C)-deviationGain (raw p j) (Function.uncurry A) ≤ _ at gain
    change 0<slack A ε p j at s
    unfold slack at b s ⊢
    linarith
  have positive (j : Fin n⊕Fin m) (ha : active p j) : 0<slack C ε p j :=
    (half_pos (slack_pos x j ha)).trans_le (margin j ha)
  let y : StrictAnswer C ε := ⟨x.p,x.q,x.rowStrategy,x.colStrategy,
    fun i hi => (row_slack C ε p i) ▸ positive (.inl i) hi,
    fun j hj => (col_slack C ε p j) ▸ positive (.inr j) hj⟩
  have comp (j : Fin n⊕Fin m) : norm₁ (normalizedDeviation y j) ≤ 2*norm₁ (normalizedDeviation x j) := by
    by_cases ha : active p j
    · rw [norm_formula x j ha,norm_formula y j ha]
      change norm₁ (raw p j)/slack C ε p j ≤ 2*(norm₁ (raw p j)/slack A ε p j)
      have vp := positive j ha
      have va := slack_pos x j ha
      change 0<slack A ε p j at va
      have num : 0≤norm₁ (raw p j) := sum_nonneg fun _ _ => abs_nonneg _
      rw [←mul_div_assoc,div_le_div_iff₀ vp va]
      nlinarith only [mul_le_mul_of_nonneg_left (margin j ha) num]
    · rw [norm_zero x j ha,norm_zero y j ha]; simp
  refine ⟨y,?_⟩
  have sum := sum_le_sum (s:=Finset.univ) fun j _ =>
    (sq_le_sq₀ (show 0≤norm₁ (normalizedDeviation y j) from sum_nonneg fun _ _ => abs_nonneg _)
      (show 0≤2*norm₁ (normalizedDeviation x j) by unfold norm₁; positivity)).mpr (comp j)
  have ma : mass y≤4*mass x := by
    simpa only [mass,mul_pow,show (2:ℝ)^2=4 by norm_num,←mul_sum] using sum
  refine (mul_le_mul_of_nonneg_right ma (sq_nonneg τ)).trans ?_
  nlinarith only [budget]

end
end GameUniqueness.EquilibriumCertificates.DiscoveryGate
