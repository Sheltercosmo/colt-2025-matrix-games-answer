import MatrixGames.EquilibriumCertificates.RationalTiltScreen

/-! # A finite decision with an arbitrarily small gap in the variance proxy

For centered rational atoms in a bounded interval, a finite rational test
retains every list with proxy at most `s` and certifies every retained
list at proxy `s + 2g`. The second moment and the tilt mesh are computed
directly from the input, including lists with zero atom weights.
-/

namespace GameUniqueness.EquilibriumCertificates.RationalNoiseScreen
open Finset Real FiniteNoiseScale
open scoped BigOperators
variable {I : Type*} [Fintype I]

def innerRadius (M g : ℚ) := min (1/(1+M)) (g/(2*(1+M)^3))
def outerRadius (M s g : ℚ) := 1+2*M/(s+2*g)
def meshWidth (M s g : ℚ) :=
  min 1 (g*(innerRadius M g)^2/(1+2*M+(s+g)*(2*outerRadius M s g+1)))

def variance (p x : I→ℚ) := ∑ i,p i*x i^2

def accepts (p x : I→ℚ) (M s g : ℚ) : Bool :=
  decide (variance p x≤s) &&
    decide (∀ q∈grid (outerRadius M s g) (meshWidth M s g),test p x s g q=true)

private theorem parameters {M s g : ℚ} (Mb : 0≤M) (sp : 0≤s) (gp : 0<g) :
    let u := innerRadius M g
    let T := outerRadius M s g
    let h := meshWidth M s g
    0<u ∧ 0<h ∧ u*M≤1 ∧ 2*u*M^3≤g ∧ 2*M≤(s+2*g)*T ∧
      h*(2*M+(s+g)*(2*T+h))≤g*u^2 := by
  let u := innerRadius M g
  let T := outerRadius M s g
  let h := meshWidth M s g
  have up : 0<u := by dsimp [u,innerRadius]; positivity
  have Tp : 0<T := by dsimp [T,outerRadius]; positivity
  have den : 0<1+2*M+(s+g)*(2*T+1) := by positivity
  have hp : 0<h := by dsimp only [h,meshWidth]; change 0<min 1 (g*u^2/(1+2*M+(s+g)*(2*T+1))); positivity
  have um := (le_div_iff₀ (by positivity : (0:ℚ)<1+M)).mp (min_le_left (1/(1+M)) (g/(2*(1+M)^3)))
  have ug := (le_div_iff₀ (by positivity : (0:ℚ)<2*(1+M)^3)).mp (min_le_right (1/(1+M)) (g/(2*(1+M)^3)))
  change u*(1+M)≤1 at um
  change u*(2*(1+M)^3)≤g at ug
  have big := div_mul_cancel₀ (2*M) (show s+2*g≠0 by positivity)
  have mesh := (le_div_iff₀ den).mp (min_le_right 1 (g*u^2/(1+2*M+(s+g)*(2*T+1))))
  change h*(1+2*M+(s+g)*(2*T+1))≤g*u^2 at mesh
  have one : h≤1 := min_le_left .. 
  refine ⟨up,hp,by linarith,?_,?_,?_⟩
  · have cub := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Mb (show M≤1+M by linarith) 3) up.le
    nlinarith only [cub,ug]
  · dsimp [T,outerRadius]; nlinarith only [big,sp,gp]
  · apply le_trans _ mesh
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [mul_le_mul_of_nonneg_left one (show 0≤s+g by positivity)]

theorem accepted_proxy {p x : I→ℚ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1)
    (centered : ∑ i,p i*x i=0) {M s g : ℚ} (Mb : 0≤M) (sp : 0≤s) (gp : 0<g)
    (bounded : ∀ i,|x i|≤M) (pass : accepts p x M s g=true) :
    ∀ t : ℝ, moment (fun i => (p i:ℝ)) (fun i => (x i:ℝ)) t≤exp (((s+2*g:ℚ):ℝ)*t^2/2) := by
  let u := innerRadius M g
  let T := outerRadius M s g
  let h := meshWidth M s g
  obtain ⟨up,hp,small,cubic,large,slack⟩ := parameters Mb sp gp
  have ps : variance p x ≤ s ∧ ∀ q∈grid T h,test p x s g q=true := by simpa [accepts,T,h] using pass
  have var := ps.1
  change 2*u*M^3≤g at cubic
  have sem : second (fun i => (p i:ℝ)) (fun i => (x i:ℝ))= (variance p x:ℝ) := by
    simp [second,variance]
  have nr (i:I) : 0≤(p i:ℝ) := by exact_mod_cast nn i
  have fr : (∑ i,(p i:ℝ))=1 := by exact_mod_cast full
  have cr : (∑ i,(p i:ℝ)*(x i:ℝ))=0 := by exact_mod_cast centered
  apply certify (p:=fun i => (p i:ℝ)) (x:=fun i => (x i:ℝ)) (nn:=nr) (total:=fr) (mean:=cr) (M:=(M:ℝ)) (u:=(u:ℝ)) (T:=(T:ℝ)) (h:=(h:ℝ)) (c:=((s+g:ℚ):ℝ)) (G:=grid T h)
  · exact_mod_cast Mb
  · exact_mod_cast up
  · exact_mod_cast hp.le
  · exact_mod_cast (show 0≤s+g by positivity)
  · exact_mod_cast (show s+g≤s+2*g by linarith)
  · intro i; change |(x i:ℝ)|≤(M:ℝ); exact_mod_cast bounded i
  · exact_mod_cast small
  · rw [sem]
    exact_mod_cast (show variance p x+2*u*M^3≤s+2*g by linarith)
  · exact_mod_cast large
  · have gap : s+2*g-(s+g)=g := by ring
    exact_mod_cast (show h*(2*M+(s+g)*(2*T+h))≤(s+2*g-(s+g))*u^2 by rw [gap]; exact slack)
  · intro t _ ht
    exact grid_covers hp ht
  · intro q hq
    apply test_sound nn full gp
    exact ps.2 q hq

theorem accepts_inner_proxy {p x : I→ℚ} (nn : ∀ i,0≤p i) (full : ∑ i,p i=1)
    {M s g : ℚ} (sp : 0≤s) (gp : 0<g) (v : variance p x≤s)
    (inner : ∀ t : ℝ, moment (fun i => (p i:ℝ)) (fun i => (x i:ℝ)) t≤exp ((s:ℝ)*t^2/2)) :
    accepts p x M s g=true := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨v,fun q _ => test_complete nn full sp gp (inner q)⟩

end GameUniqueness.EquilibriumCertificates.RationalNoiseScreen
