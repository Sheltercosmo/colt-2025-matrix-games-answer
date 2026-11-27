import MatrixGames.EquilibriumCertificates.ConfidenceSchedule

/-! # Confidence calibration for rectangular dyadic discovery

At a stage of size k the first sweep reads every cell k times. A validation
block has Kk observations before rounding, where K is the number of cells.
The two error bounds use the same normalized margin threshold.
-/

namespace GameUniqueness.EquilibriumCertificates.DiscoveryScale
open Filter Real Finset
open scoped BigOperators ENNReal Topology
noncomputable section

def charge (D : ℕ) (L : ℝ) (j : ℕ) := L+log (32*(D:ℝ))+log (((j:ℝ)+1)*(j+2))
def gate (K D : ℕ) (c L : ℝ) (j : ℕ) := sqrt (max (128*c*log (32*(K:ℝ))/(2:ℝ)^j)
  (64*c*charge D L j/((K:ℝ)*(2:ℝ)^j)))

theorem gate_pos {K : ℕ} (hk : 0<K) (D : ℕ) {c : ℝ} (hc : 0<c) (L : ℝ) (j : ℕ) :
    0<gate K D c L j := by
  have kp : (1:ℝ)≤K := by exact_mod_cast hk
  have lg := log_pos (by linarith : 1<32*(K:ℝ))
  exact sqrt_pos.mpr ((by positivity : 0<128*c*log (32*(K:ℝ))/(2:ℝ)^j).trans_le (le_max_left ..))

theorem gate_sq {K : ℕ} (hk : 0<K) (D : ℕ) {c : ℝ} (hc : 0<c) (L : ℝ) (j : ℕ) :
    (gate K D c L j)^2=max (128*c*log (32*(K:ℝ))/(2:ℝ)^j)
      (64*c*charge D L j/((K:ℝ)*(2:ℝ)^j)) := by
  apply sq_sqrt
  exact (sqrt_pos.mp (gate_pos hk D hc L j)).le

theorem pilot_risk (K D : ℕ) (hk : 0<K) {c : ℝ} (hc : 0<c) (L : ℝ) (j : ℕ) :
    2*(K:ℝ)*exp (-((2:ℝ)^j*(gate K D c L j)^2)/(128*c)) ≤ 1/16 := by
  have kp : (0:ℝ)<K := by exact_mod_cast hk
  have h := (le_max_left (128*c*log (32*(K:ℝ))/(2:ℝ)^j) (64*c*charge D L j/((K:ℝ)*(2:ℝ)^j))).trans_eq (gate_sq hk D hc L j).symm
  have a := (div_le_iff₀ (by positivity : 0<(2:ℝ)^j)).mp h
  have le : -((2:ℝ)^j*(gate K D c L j)^2)/(128*c)≤-log (32*(K:ℝ)) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr le) (by positivity : 0≤2*(K:ℝ))).trans_eq ?_
  rw [exp_neg,exp_log (by positivity)]
  field_simp; ring

theorem validation_risk (K D : ℕ) (hk : 0<K) (hd : 0<D) {c δ : ℝ} (hc : 0<c) (dp : 0<δ) (j : ℕ) :
    let L := log (1/δ)
    2*(D:ℝ)*exp (-((K:ℝ)*(2:ℝ)^j*(gate K D c L j)^2)/(64*c)) ≤ δ/(16*((j:ℝ)+1)*(j+2)) := by
  let L := log (1/δ)
  have kp : (0:ℝ)<K := by exact_mod_cast hk
  have dd : (0:ℝ)<D := by exact_mod_cast hd
  have h := (le_max_right (128*c*log (32*(K:ℝ))/(2:ℝ)^j) (64*c*charge D L j/((K:ℝ)*(2:ℝ)^j))).trans_eq (gate_sq hk D hc L j).symm
  have a := (div_le_iff₀ (by positivity : 0<(K:ℝ)*(2:ℝ)^j)).mp h
  have le : -((K:ℝ)*(2:ℝ)^j*(gate K D c L j)^2)/(64*c)≤-charge D L j := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr le) (by positivity : 0≤2*(D:ℝ))).trans_eq ?_
  rw [exp_neg,charge,exp_add,exp_add]
  dsimp [L]
  rw [exp_log (by positivity),exp_log (by positivity),exp_log (by positivity)]
  field_simp
  ring

private theorem choose_stage (X : ℝ) (pos : 0≤X) :
    ∃ J : ℕ, X≤(2:ℝ)^J ∧ (2:ℝ)^J≤2*(1+X) ∧ (J:ℝ)≤2*log (1+X)+1 := by
  let y := log (1+X)/log 2
  have l2 : 1/2≤log 2 := by linarith [log_two_gt_d9]
  have lp : 0<log 2 := by linarith
  have xx : 0<1+X := by linarith
  have ly : 0≤log (1+X) := log_nonneg (by linarith)
  have yp : 0≤y := div_nonneg ly lp.le
  let J := ⌈y⌉₊
  have lo : y≤(J:ℝ) := Nat.le_ceil _
  have hi : (J:ℝ)≤y+1 := (Nat.ceil_lt_add_one yp).le
  refine ⟨J,?_,?_,?_⟩
  · have a := (div_le_iff₀ lp).mp lo
    have b := exp_le_exp.mpr a
    rw [exp_log xx,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at b
    linarith
  · have a := mul_le_mul_of_nonneg_right hi lp.le
    rw [add_mul,one_mul,div_mul_cancel₀ (log (1+X)) lp.ne'] at a
    have b := exp_le_exp.mpr a
    rwa [exp_add,exp_log xx,exp_log (by norm_num : (0:ℝ)<2),exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),mul_comm (1+X)] at b
  · apply hi.trans
    apply add_le_add_right
    apply (div_le_iff₀ lp).mpr
    nlinarith [mul_le_mul_of_nonneg_left l2 ly]

private theorem index_growth (x L : ℝ) (hx : 0≤x) (large : 64≤L) (small : log (2+log (2+x))≤L/8)
    (X : ℝ) (hX : 0≤X) (bound : X≤4096*x*L) {J : ℕ} (size : (J:ℝ)≤2*log (1+X)+1) :
    log ((J:ℝ)+2) ≤ L/2 := by
  have lpos : 0<L := by linarith
  have inside : 1+X ≤ 4096*(2+x)*(1+L) := by nlinarith
  have get := log_le_log (by linarith : 0<1+X) inside
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity)] at get
  have powlog : log (4096:ℝ) ≤ 12 := by
    rw [show (4096:ℝ)=2^12 by norm_num,log_pow]; norm_num; linarith [log_two_lt_d9]
  have Llog := log_le_sub_one_of_pos (by linarith : 0<1+L)
  have xlog : 2+log (2+x) ≤ exp (L/8) := (log_le_iff_le_exp (by have := log_nonneg (by linarith : 1≤2+x); linarith)).mp small
  have huge : 2*L+30≤18*exp (L/8) := by linarith [add_one_le_exp (L/8)]
  have gap : (20:ℝ)≤exp (3*L/8) := by linarith [add_one_le_exp (3*L/8)]
  have ex : exp (L/2)=exp (L/8)*exp (3*L/8) := by rw [←exp_add]; congr 1; ring
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [ex]
  nlinarith only [get,powlog,Llog,xlog,huge,size,mul_le_mul_of_nonneg_left gap (exp_pos (L/8)).le]

private theorem charge_later (D J r : ℕ) {L : ℝ} (large : 64≤L)
    (dim : log (32*(D:ℝ))≤L) (start : log ((J:ℝ)+2)≤L/2) :
    charge D L (J+r) ≤ 3*L*(2:ℝ)^r := by
  have left : ((J:ℝ)+r+1)≤((J:ℝ)+2)*(1+r) := by nlinarith [Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) J]
  have right : ((J:ℝ)+r+2)≤((J:ℝ)+2)*(1+r) := by nlinarith [Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) J]
  have b := mul_le_mul left right (by positivity) (by positivity)
  have g := log_le_log (by positivity) b
  rw [←sq,log_pow,log_mul (x:=(J:ℝ)+2) (y:=1+(r:ℝ)) (by positivity) (by positivity)] at g
  norm_num at g
  have l := log_le_sub_one_of_pos (show 0<1+(r:ℝ) by positivity)
  have pow : ((r:ℝ)+1) ≤ (2:ℝ)^r := by exact_mod_cast Nat.lt_two_pow_self (n:=r)
  unfold charge
  push_cast
  calc
    _ ≤ 3*L+2*(r:ℝ) := by linarith only [g,start,dim,l]
    _ ≤ 3*L*((r:ℝ)+1) := by nlinarith only [mul_nonneg (show 0≤3*L-2 by linarith) (Nat.cast_nonneg (α:=ℝ) r)]
    _ ≤ _ := mul_le_mul_of_nonneg_left pow (by linarith)

/-- A single cutoff works for every later stage, even as the summable error
budget decreases. The first successful stage costs at most a constant times
the number of cells plus the smaller dimension times certificate precision. -/
theorem cutoff {K D s : ℕ} (kp : 0<K) (sp : 0<s) (sk : s≤K)
    {c M L : ℝ} (cp : 0<c) (mp : 0≤M) (large : 64≤L)
    (pilot : (K:ℝ)*log (32*(K:ℝ)) ≤ s*L) (dim : log (32*(D:ℝ))≤L)
    (double : log (2+log (2+c*M))≤L/8) :
    ∃ J : ℕ, (∀ j≥J, M*(2*gate K D c L j)^2 ≤ 1) ∧
      (K:ℝ)*2^J ≤ 2*K+8192*s*c*M*L := by
  have kpos : (0:ℝ)<K := by exact_mod_cast kp
  have spos : (1:ℝ)≤s := by exact_mod_cast sp
  have cast_sk : (s:ℝ)≤K := by exact_mod_cast sk
  have lp : 0<L := by linarith
  let X := 4096*(s:ℝ)*c*M*L/K
  have xpos : 0≤X := by dsimp [X]; positivity
  have upper : X ≤ 4096*(c*M)*L := by
    apply (div_le_iff₀ kpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right cast_sk (show 0≤4096*c*M*L by positivity)]
  obtain ⟨J,lo,hi,idx⟩ := choose_stage X xpos
  have enough := (div_le_iff₀ kpos).mp lo
  have start := index_growth (c*M) L (by positivity) large double X xpos upper idx
  refine ⟨J,?_,?_⟩
  · intro j later
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le later
    have base : 512*c*M*log (32*(K:ℝ)) ≤ (2:ℝ)^J := by
      apply le_of_mul_le_mul_right (a:= (K:ℝ)) _ kpos
      nlinarith only [enough,mul_le_mul_of_nonneg_left pilot (show 0≤512*c*M by positivity),
        show 0≤s*c*M*L by positivity]
    have pJ : 512*c*M*log (32*(K:ℝ))≤(2:ℝ)^(J+r) :=
      base.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))
    have tail := charge_later D J r large dim start
    have bounds : 256*c*M*charge D L (J+r) ≤ (K:ℝ)*2^(J+r) := by
      rw [pow_add]
      have f := mul_le_mul_of_nonneg_right enough (show 0≤(2:ℝ)^r by positivity)
      have pos := mul_le_mul_of_nonneg_right spos (show 0≤c*M*L*(2:ℝ)^r by positivity)
      nlinarith only [f,pos,mul_le_mul_of_nonneg_left tail (show 0≤256*c*M by positivity),
        show 0≤c*M*L*(2:ℝ)^r by positivity]
    rw [show M*(2*gate K D c L (J+r))^2=4*M*(gate K D c L (J+r))^2 by ring,gate_sq kp D cp]
    rcases le_total (128*c*log (32*(K:ℝ))/(2:ℝ)^(J+r))
      (64*c*charge D L (J+r)/((K:ℝ)*2^(J+r))) with h|h
    · rw [max_eq_right h,mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    · rw [max_eq_left h,mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
  · have b := mul_le_mul_of_nonneg_right hi kpos.le
    dsimp [X] at b
    field_simp at b
    nlinarith

/-- Translate the dimension and iterated-logarithm conditions in the
rectangular theorem into the numerical hypotheses of the stage cutoff. -/
theorem rectangular_cutoff {n m : ℕ} (hn : 2≤n) (hm : 2≤m)
    {b x L : ℝ} (bp : 0≤b) (xp : 0≤x) (upper : x≤4*b*(n+m:ℕ))
    (dimensions : 1024*(max n m:ℕ)*log (2*(n*m:ℕ)) ≤ L)
    (scales : 1024*log (2+log (2+b*(n+m:ℕ)*log (2*(n*m:ℕ)))) ≤ L) :
    64≤L ∧ ((n*m:ℕ):ℝ)*log (32*(n*m:ℕ)) ≤ (min n m:ℕ)*L ∧
    log (32*(n+m:ℕ))≤L ∧ log (2+log (2+x))≤L/8 := by
  let K : ℝ := (n*m:ℕ)
  let D : ℝ := (n+m:ℕ)
  let s : ℝ := (min n m:ℕ)
  let t : ℝ := (max n m:ℕ)
  change 1024*t*log (2*K)≤L at dimensions
  change 1024*log (2+log (2+b*D*log (2*K)))≤L at scales
  change x≤4*b*D at upper
  change 64≤L ∧ K*log (32*K)≤s*L ∧ log (32*D)≤L ∧ log (2+log (2+x))≤L/8
  have k4 : (4:ℝ)≤K := by dsimp [K]; exact_mod_cast Nat.mul_le_mul hn hm
  have d4 : (4:ℝ)≤D := by dsimp [D]; exact_mod_cast Nat.add_le_add hn hm
  have s2 : (2:ℝ)≤s := by dsimp [s]; exact_mod_cast le_min hn hm
  have t2 : (2:ℝ)≤t := by dsimp [t]; exact_mod_cast hn.trans (le_max_left n m)
  have dk : D≤K := by
    have a : (2:ℝ)≤n := by exact_mod_cast hn
    have b : (2:ℝ)≤m := by exact_mod_cast hm
    dsimp [K,D]; push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  have st : s*t=K := by
    dsimp [s,t,K]; push_cast
    rcases le_total n m with h|h <;> simp [h] <;> ring
  have twoLog : 1≤log (2*K) := by
    have h := log_le_log (by norm_num : (0:ℝ)<2^3) (show (2:ℝ)^3≤2*K by linarith)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9]
  have large : 64≤L := by nlinarith [mul_le_mul_of_nonneg_left twoLog (show 0≤t by linarith)]
  have lk : log (32*K)≤5*log (2*K) := by
    rw [show 32*K=2^4*(2*K) by ring,log_mul (by norm_num) (by positivity),log_pow]
    norm_num; linarith [log_two_lt_d9]
  have pil : K*log (32*K)≤s*L := by
    calc
      K*log (32*K) = s*t*log (32*K) := by rw [st]
      _ ≤ s*L := by nlinarith only [mul_le_mul_of_nonneg_left dimensions (show 0≤s by linarith),
      mul_le_mul_of_nonneg_left lk (show 0≤s*t by positivity),
      show 0≤s*t*log (2*K) by positivity]
  have dim := (log_le_log (show 0<32*D by positivity) (mul_le_mul_of_nonneg_left dk (by norm_num : (0:ℝ)≤32))).trans lk
  let z := 2+b*D*log (2*K)
  have z2 : 2≤z := by dsimp [z]; linarith [show 0≤b*D*log (2*K) by positivity]
  have cmp : 2+x≤4*z := by
    dsimp [z]
    nlinarith [mul_le_mul_of_nonneg_left twoLog (show 0≤b*D by positivity)]
  have hx := log_le_log (by linarith : 0<2+x) cmp
  rw [log_mul (by norm_num) (by positivity)] at hx
  have zlog := log_nonneg (show 1≤z by linarith)
  have lx := log_nonneg (show 1≤2+x by linarith)
  have four : log (4:ℝ) ≤ 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num; linarith [log_two_lt_d9]
  have sx := log_le_log (by linarith : 0<2+log (2+x)) (show 2+log (2+x) ≤ 2*(2+log z) by linarith)
  rw [log_mul (by norm_num) (by positivity)] at sx
  change 1024*log (2+log z)≤L at scales
  exact ⟨large,pil,by nlinarith [mul_le_mul_of_nonneg_right t2 (show 0≤log (2*K) by linarith)],
    by linarith [log_two_lt_d9]⟩

end
end GameUniqueness.EquilibriumCertificates.DiscoveryScale
