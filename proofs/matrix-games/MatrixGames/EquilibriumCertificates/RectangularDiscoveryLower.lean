import MatrixGames.EquilibriumCertificates.HiddenRowCertificates
import MatrixGames.EquilibriumCertificates.PairedActionCoverage
import MatrixGames.EquilibriumCertificates.PointwiseConfidenceContinuity
import MatrixGames.EquilibriumCertificates.CompetitiveCost

/-! # The rectangular price of discovering an equilibrium certificate -/

namespace GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch
open MeasureTheory Real Set Function
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {n m r k : ℕ}

/-- An explicit family of matrices has linear named cost. Finding which row
supports its certificate costs a fraction of the full matrix on at least one
member for every globally correct procedure. -/
theorem hidden_row_separation {P : Rule (r+1) (k+1)} {c : ℝ≥0} {ε δ : ℝ}
    (correct : globallyCorrect P c ε δ) (hr : 2≤r) (hk : 0<k) (hc : 0<c)
    (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    ∃ A : Board (r+1) (k+1), ENNReal.ofReal ((r:ℝ)*k/256) ≤ expected P (noiseless A c) ∧
      pointwise A c ε δ ≤ ENNReal.ofReal (82944*((r:ℝ)+k+2)) := by
  haveI : NeZero k := ⟨hk.ne'⟩
  let L := log (1/δ)
  have nn : 0≤L := log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  let g := 8*ε+sqrt ((c:ℝ)*L)
  have gp : 0<g := by dsimp [g]; positivity
  have gap : 4*ε<g := by dsimp [g]; linarith [sqrt_nonneg ((c:ℝ)*L)]
  let t := ε/(4*g)
  have tp : 0<t := div_pos he (by positivity)
  have one : t≤1 := (div_le_iff₀ (by positivity : 0<4*g)).mpr (by linarith)
  have tg : t*g=ε/4 := by dsimp [t]; field_simp; ring
  let B := 2*g/t
  have big : t*B=2*g := by dsimp [B]; field_simp
  have bp : 0≤B := (div_pos (by positivity) tp).le
  let H := 4*(k:ℝ)*(B+g)
  have dec (M : Marks r k) (i j : Fin r) p q
      (hi : Good (matrix M (some i) g B H) ε p q) (hj : Good (matrix M (some j) g B H) ε p q) : i=j := by
    by_cases diff : i=j
    · exact diff
    · have easy : t*g≤ε := by rw [tg]; linarith
      exact ((lt_asymm (secret_heaviest M i he tp.le one gap easy bp big.ge (le_refl H) hi (Ne.symm diff)))
        (secret_heaviest M j he tp.le one gap easy bp big.ge (le_refl H) hj diff)).elim
  obtain ⟨M,i,hard⟩ := exists_expensive_plant correct hr hk hd.le small
    (fun M => matrix M none g B H) (fun M i => matrix M (some i) g B H) ordinary
    (fun M i v a => matrix_locality M i v a g B H) (fun M i a => matrix_plant M i a g B H) dec
  have smallPay : 2*t*g≤ε := by rw [mul_assoc,tg]; linarith
  refine ⟨_,hard,named_cost M i hc he hd small tp.le one gp smallPay big.ge ?_⟩
  change (c:ℝ)*L ≤ g^2
  dsimp [g]
  nlinarith [sq_sqrt (mul_nonneg c.coe_nonneg nn),mul_nonneg he.le (sqrt_nonneg ((c:ℝ)*L))]

/-- The ratio of any correct procedure to the optimal named one is at least
one on a board with positive finite pointwise cost. -/
theorem one_le_competitive (hn : 2≤n) (hm : 2≤m) {c : ℝ≥0} {ε δ : ℝ}
    (hc : 0<c) (he : 0<ε) (hd : 0<δ) (hd' : δ<1) :
    1 ≤ competitive n m c ε δ := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero m := ⟨by omega⟩
  let A : Board n m := 0
  have cf := pointwise_ge_paired_action_coverage A c ε δ
  have qpos : 0<(1:ℝ≥0∞)-ENNReal.ofReal δ := tsub_pos_iff_lt.mpr (by
    rw [←ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hd')
  have npos : 0<(↑(n/2 : ℕ):ℝ≥0∞) := by exact_mod_cast (show 0<n/2 by omega)
  have pp : pointwise A c ε δ ≠ 0 := (lt_of_lt_of_le (ENNReal.mul_pos_iff.mpr
    ⟨npos.trans_le (le_max_left _ _),qpos⟩) cf).ne'
  have pf := pointwise_ne_top_of_confidence A hc he hd hd'.le
  apply le_iInf; intro P
  apply le_trans _ (named_ratio_le P.1 A c ε δ)
  rw [←ENNReal.div_self pp pf]
  exact ENNReal.div_le_div_right (iInf_le (fun Q : {Q : Rule n m // globallyCorrect Q c ε δ} =>
    ⨆ E : CellLaws A c, expected Q.1 E) P) _

private theorem dimension_bound {r k : ℕ} (hr : 2≤r) (hk : 0<k) :
    ((min (r+1) (k+1):ℕ):ℝ)/200000000*(82944*((r:ℝ)+k+2)) ≤ (r:ℝ)*k/256 := by
  have ar : (2:ℝ)≤r := by exact_mod_cast hr
  have ak : (1:ℝ)≤k := by exact_mod_cast hk
  rcases le_total r k with h|h
  · rw [min_eq_left (Nat.succ_le_succ h),Nat.cast_succ]
    have rk : (r:ℝ)≤k := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left rk (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_left ar (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left ak (Nat.cast_nonneg (α:=ℝ) r)]
  · rw [min_eq_right (Nat.succ_le_succ h),Nat.cast_succ]
    have kr : (k:ℝ)≤r := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left kr (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left ar (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left ak (Nat.cast_nonneg (α:=ℝ) r)]

/-- On unrestricted matrices with two or more actions on each side, the
price of adaptation grows at least linearly in the shorter side. -/
theorem competitive_discovery_lower (hn : 2≤n) (hm : 2≤m) {c : ℝ≥0} {ε δ : ℝ}
    (hc : 0<c) (he : 0<ε) (hd : 0<δ) (small : δ≤1/10) :
    ENNReal.ofReal ((min n m : ℕ)/200000000 : ℝ) ≤ competitive n m c ε δ := by
  cases n with
  | zero => omega
  | succ r =>
    cases m with
    | zero => omega
    | succ k =>
      by_cases hr : 2≤r
      · apply le_iInf
        intro P
        have hk : 0<k := by omega
        obtain ⟨A,hard,easy⟩ := hidden_row_separation P.2 hr hk hc he hd small
        apply le_trans _ (named_ratio_le P.1 A c ε δ)
        have pf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top easy
        apply (ENNReal.le_div_iff_mul_le (Or.inr ?_) (Or.inl pf)).mpr
        · apply (mul_le_mul_left' easy _).trans
          rw [←ENNReal.ofReal_mul (by positivity)]
          exact (ENNReal.ofReal_le_ofReal (dimension_bound hr hk)).trans
            (hard.trans (le_iSup _ (noiseless A c)))
        · have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
          have kp : 0<(k:ℝ) := by exact_mod_cast hk
          exact ((ENNReal.ofReal_pos.mpr (by positivity : 0<(r:ℝ)*k/256)).trans_le
            (hard.trans (le_iSup _ (noiseless A c)))).ne'
      · have rr : r=1 := by omega
        subst r
        apply le_trans _ (one_le_competitive hn hm hc he hd (by linarith))
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by rw [min_eq_left (by omega)]; norm_num)

end
end GameUniqueness.EquilibriumCertificates.AdaptiveExperiment.HiddenSearch

