import MatrixGames.EquilibriumCertificates.RectangularCompetitiveUpper

/-! # Optimal worst-case query cost of one learner on the hidden-row family -/
namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch
open Real RectangularLearning
open scoped ENNReal NNReal
noncomputable section
variable {r k : ℕ} {ε δ : ℝ} {c : ℝ≥0}

/-- Run the common rectangular learner at a confidence strong enough for its
short-side guarantee. The original confidence remains the lower-bound benchmark. -/
def familyLog (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) : ℝ := max (log (1/δ))
  (max (1024*(max n m:ℕ)*log (2*(n*m:ℕ)))
    (1024*log (2+log (2+(c:ℝ)/ε^2*(n+m:ℕ)*log (2*(n*m:ℕ))))))

def familyConfidence (n m : ℕ) (c : ℝ≥0) (ε δ : ℝ) := exp (-familyLog n m c ε δ)

theorem family_confidence_spec (n m : ℕ) (c : ℝ≥0) (ε : ℝ) {δ : ℝ} (hd : 0<δ) :
    let β := familyConfidence n m c ε δ
    0<β ∧ β≤δ ∧ High n m c ε β := by
  let L := familyLog n m c ε δ
  have pos : 0<familyConfidence n m c ε δ := exp_pos _
  have eq : log (1/familyConfidence n m c ε δ)=L := by simp [familyConfidence,one_div,log_inv,L]
  refine ⟨pos,?_,?_⟩
  · change exp (-L)≤δ
    rw [←exp_log hd]
    apply exp_le_exp.mpr
    have bound := le_max_left (log (1/δ)) (max (1024*(max n m:ℕ)*log (2*(n*m:ℕ)))
      (1024*log (2+log (2+(c:ℝ)/ε^2*(n+m:ℕ)*log (2*(n*m:ℕ)))))) 
    change log (1/δ)≤L at bound
    rw [one_div,log_inv] at bound
    linarith only [bound]
  · unfold High
    rw [eq]
    exact ⟨(le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩

def familyGap (r k : ℕ) (c : ℝ≥0) (ε δ : ℝ) := 8*ε+sqrt ((c:ℝ)*familyLog (r+1) (k+1) c ε δ)
def familyBoard (r k : ℕ) (c : ℝ≥0) (ε δ : ℝ) (M : Marks r k) (s : Fin r) : Board (r+1) (k+1) :=
  let g := familyGap r k c ε δ
  let t := ε/(4*g)
  let B := 2*g/t
  matrix M (some s) g B (4*(k:ℝ)*(B+g))

/-- Every member is cheap when named, every globally correct learner must spend
a constant fraction of the rectangular board on some member, and one globally correct
learner costs at most a universal multiple of its area on every member and every
admissible choice of the observation laws. -/
theorem planted_family_query_cost (hr : 2≤r) (hk : 2≤k) (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    let A := familyBoard r k c ε δ
    (∀ M s,pointwise (A M s) c ε δ ≤ ENNReal.ofReal (82944*((r:ℝ)+k+2))) ∧
    (∀ P : Rule (r+1) (k+1), globallyCorrect P c ε δ → ∃ M s,
      ENNReal.ofReal ((r:ℝ)*k/256)≤expected P (noiseless (A M s) c)) ∧
    ∃ P : Rule (r+1) (k+1), globallyCorrect P c ε δ ∧ ∀ M s (E : CellLaws (A M s) c),
      expected P E ≤ ENNReal.ofReal (2*294912*82944*extractionConstant)*((r+1)*(k+1):ℕ) := by
  let n := r+1
  let m := k+1
  let β := familyConfidence n m c ε δ
  let L := familyLog n m c ε δ
  let g := familyGap r k c ε δ
  let t := ε/(4*g)
  let B := 2*g/t
  let H := 4*(k:ℝ)*(B+g)
  let A := familyBoard r k c ε δ
  have hn : 2≤n := by dsimp [n]; omega
  have hm : 2≤m := by dsimp [m]; omega
  haveI : Nontrivial (Fin (r+1)) := Fin.nontrivial_iff_two_le.mpr hn
  haveI : Nontrivial (Fin (k+1)) := Fin.nontrivial_iff_two_le.mpr hm
  haveI : NeZero k := ⟨by omega⟩
  obtain ⟨bp,bd,hi⟩ := family_confidence_spec n m c ε hd
  have bs : β≤1/10 := bd.trans small
  have eb : log (1/β)=L := by simp [β,familyConfidence,one_div,L]
  have ln : 0≤L := by rw [←eb]; exact log_nonneg ((le_div_iff₀ bp).mpr (by linarith))
  have gp : 0<g := by dsimp [g,familyGap]; positivity
  have gap : 4*ε<g := by dsimp [g,familyGap]; linarith [sqrt_nonneg ((c:ℝ)*L)]
  have tp : 0<t := div_pos he (by positivity)
  have one : t≤1 := (div_le_iff₀ (by positivity : 0<4*g)).mpr (by linarith)
  have tg : t*g=ε/4 := by dsimp [t]; field_simp; ring
  have big : t*B=2*g := by dsimp [B]; field_simp
  have bz : 0≤B := (div_pos (by positivity) tp).le
  have cal : (c:ℝ)*log (1/β)≤g^2 := by
    rw [eb]; change (c:ℝ)*L≤(8*ε+sqrt ((c:ℝ)*L))^2
    nlinarith [sq_sqrt (mul_nonneg c.coe_nonneg ln),mul_nonneg he.le (sqrt_nonneg ((c:ℝ)*L))]
  have price (M : Marks r k) (i : Fin r) : pointwise (A M i) c ε β≤ENNReal.ofReal (82944*((r:ℝ)+k+2)) :=
    named_cost M i hc he bp bs tp.le one gp (by rw [mul_assoc,tg]; linarith) big.ge cal
  refine ⟨fun M i => (pointwise_mono_error (A M i) c ε bd).trans (price M i),?_,?_⟩
  · intro P correct
    apply exists_expensive_plant correct hr (by omega : 0<k) hd.le small (fun M => matrix M none g B H)
      (fun M i => A M i) ordinary (fun M i v a => matrix_locality M i v a g B H) (fun M i a => matrix_plant M i a g B H)
    intro M i j p q v w
    by_contra diff
    have easy : t*g≤ε := by rw [tg]; linarith
    exact (lt_asymm (secret_heaviest M i he tp.le one gap easy bz big.ge le_rfl v (Ne.symm diff)))
      (secret_heaviest M j he tp.le one gap easy bz big.ge le_rfl w diff)
  · let P := learner (n:=r+1) (m:=k+1) he c β
    have correct := RectangularLearning.correct he hc bp hn hm bs hi
    refine ⟨P,fun X E => ⟨(correct X E).1,(correct X E).2.trans (ENNReal.ofReal_le_ofReal bd)⟩,?_⟩
    intro M s E
    have low := pointwise_envelope_lower (A M s) hc he bp bs
    have bound := (expected_envelope he hc bp hn hm bs hi E).trans
      (mul_le_mul_left' (low.trans (mul_le_mul_left' (price M s) _)) _)
    have dim : (min n m:ℕ)*(n+m)≤2*(n*m) := by
      rw [Nat.mul_add]; nlinarith only [Nat.mul_le_mul_right n (min_le_right n m),Nat.mul_le_mul_right m (min_le_left n m)]
    have dimr : (min n m:ℝ)*((r:ℝ)+k+2)≤2*((n*m:ℕ):ℝ) := by
      have cast : (min n m:ℝ)*((n:ℝ)+m)≤2*((n*m:ℕ):ℝ) := by exact_mod_cast dim
      simpa only [n,m,Nat.cast_succ,show (r:ℝ)+1+((k:ℝ)+1)=(r:ℝ)+k+2 by ring] using cast
    apply bound.trans
    have nn := extractionConstant_pos.le
    rw [show (294912:ℝ≥0∞)=ENNReal.ofReal (294912:ℝ) by norm_num,
      show ((min n m:ℕ):ℝ≥0∞)=ENNReal.ofReal ((min n m:ℕ):ℝ) from (ENNReal.ofReal_natCast _).symm,
      show (((r+1)*(k+1):ℕ):ℝ≥0∞)=ENNReal.ofReal ((n*m:ℕ):ℝ) from (ENNReal.ofReal_natCast _).symm,
      ←ENNReal.ofReal_mul (by norm_num : 0≤(294912:ℝ)),
      ←ENNReal.ofReal_mul nn,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have x := mul_le_mul_of_nonneg_left dimr (by positivity : 0≤294912*82944*extractionConstant)
    push_cast at *
    nlinarith only [x]

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch
