import MatrixGames.FairLatticeAnticoncentration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Counting nonnegative integer labels and covering arithmetically structured
Euclidean directions. No volume formula for high dimensional balls is needed. -/
namespace GameUniqueness.LatticeShellNet
open Set Real Finset
open scoped BigOperators

/-- A weighted geometric-series count of all bounded integer vectors whose
mean coordinate is at most u. The coordinate cap B is absent in the cost. -/
theorem code_count {s B : ℕ} (T : Finset (Fin s → Fin (B+1))) {u : ℝ}
    (hu : 0<u) (cap : ∀ p∈T, (∑ i, ((p i).val:ℝ))≤s*u) :
    (T.card:ℝ) ≤ (exp 1*(1+u))^s := by
  classical
  let q := exp (-u⁻¹)
  have q0 : 0<q := exp_pos _
  have q1 : q<1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hu))
  have bound : (∑ j : Fin (B+1), q^j.val)≤1+u := by
    rw [Fin.sum_univ_eq_sum_range]
    have h := geom_sum_mul_neg q (B+1)
    have z : 1 ≤ (1+u)*(1-q) := by
      have a := add_one_le_exp u⁻¹
      have eq : q*exp u⁻¹=1 := by dsimp [q]; rw [←exp_add]; simp
      have sm := mul_le_mul_of_nonneg_left a q0.le
      rw [eq] at sm
      have h' := mul_le_mul_of_nonneg_left sm hu.le
      rw [show u*(q*(u⁻¹+1))=q+u*q by field_simp; ring] at h'
      linarith
    apply le_of_mul_le_mul_right _ (sub_pos.mpr q1)
    linarith only [z,h,pow_nonneg q0.le (B+1)]
  let f (p : Fin s → Fin (B+1)) := ∏ i, q^(p i).val
  have fw (p : Fin s → Fin (B+1)) (hp : p∈T) : 1≤(exp 1)^s*f p := by
    have eq : f p=exp (-u⁻¹*∑ i,((p i).val:ℝ)) := by
      dsimp only [f,q]
      simp only [←Real.exp_nat_mul,←Real.exp_sum,Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [eq,←exp_nat_mul,←exp_add,one_le_exp_iff]
    have a := mul_le_mul_of_nonneg_left (cap p hp) (inv_pos.mpr hu).le
    rw [show u⁻¹*((s:ℝ)*u)=(s:ℝ) by field_simp] at a
    linarith
  have b : (∑ p ∈ T, f p)≤(1+u)^s := by
    have ext := sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun i _ _ => (Finset.prod_nonneg (fun j _ => pow_nonneg q0.le (i j).val) : 0≤f i))
    apply ext.trans
    have id := (Fintype.prod_sum (fun (_:Fin s) (j:Fin (B+1)) => q^j.val)).symm
    change (∑ p : Fin s → Fin (B+1), ∏ i, q^(p i).val)≤_
    rw [id,prod_const,card_univ,Fintype.card_fin]
    apply pow_le_pow_left₀ (sum_nonneg (fun i _ => pow_nonneg q0.le _)) bound
  have main := sum_le_sum fw
  simpa only [sum_const,nsmul_eq_mul,mul_one,←Finset.mul_sum] using
    (main.trans (by rw [←Finset.mul_sum,mul_pow]; exact mul_le_mul_of_nonneg_left b (by positivity)))

private theorem same_code {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y p : E}
    (hx : ‖x‖=1) (hy : ‖y‖=1) {D α θ η : ℝ} (hD : 0<D) (hθ : D≤θ) (hη : D≤η)
    (a : dist (θ • x) p ≤ α) (b : dist (η • y) p ≤ α) :
    dist x y ≤ 4*α/D := by
  have t := hD.trans_le hθ
  have e := hD.trans_le hη
  have cross := (dist_triangle_right (θ • x) (η • y) p).trans (add_le_add a b)
  have ed := abs_norm_sub_norm_le (θ • x) (η • y)
  rw [norm_smul,norm_smul,hx,hy,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos t,abs_of_pos e] at ed
  rw [←dist_eq_norm] at ed
  have shift : dist (η • y) (θ • y) ≤ α+α := by
    rw [dist_eq_norm,←sub_smul,norm_smul,hy,mul_one,Real.norm_eq_abs,abs_sub_comm]
    exact ed.trans cross
  have total := (dist_triangle (θ • x) (η • y) (θ • y)).trans (add_le_add cross shift)
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos t,←dist_eq_norm] at total
  apply (le_div_iff₀ hD).mpr
  nlinarith only [total,mul_le_mul_of_nonneg_right hθ (dist_nonneg (x:=x) (y:=y))]

abbrev E (s : ℕ) := EuclideanSpace ℝ (Fin s)

/-- An internal net for any chosen subset of the positive unit sphere with
an integer-lattice hit at a scale in [D,2D]. Its centers retain all
properties defining S, including the lower bound on the LCD. -/
theorem internal {s : ℕ} (hs : 0<s) (S : Set (E s)) {D α : ℝ} (hD : 0<D) (ha : 0≤α) (hα : α≤D)
    (unit : ∀ x∈S, ‖x‖=1) (pos : ∀ x∈S, ∀ i, 0≤x i)
    (hit : ∀ x∈S, ∃ θ ∈ Icc D (2*D), FairLatticeAnticoncentration.latticeEnergy (fun i => x i) θ≤α^2) :
    ∃ T : Finset (E s), (↑T : Set (E s)) ⊆ S ∧
      (T.card:ℝ)≤(exp 1*(1+3*D/sqrt s))^s ∧ ∀ x∈S, ∃ y∈T, dist x y≤4*α/D := by
  classical
  have ss : 0<sqrt s := sqrt_pos.mpr (by exact_mod_cast hs)
  let B := ⌈3*D⌉₊
  choose t theta found using hit
  let r (x : S) (i : Fin s) := round (t x x.property*x.val i)
  have non (x : S) (i : Fin s) : 0≤r x i := by
    unfold r
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by linarith only [mul_nonneg (hD.trans_le (theta x x.property).1).le (pos x x.property i)])
  let v (x : S) : E s := (WithLp.equiv 2 _).symm (fun i => (r x i:ℝ))
  have near (x : S) : dist ((t x x.property) • x.val) (v x)≤α := by
    rw [EuclideanSpace.dist_eq,sqrt_le_left ha]
    simpa only [Real.dist_eq,sq_abs,PiLp.smul_apply,smul_eq_mul] using found x x.property
  have rad (x : S) : ‖v x‖≤3*D := by
    have u := dist_triangle (0:E s) (t x x.property • x.val) (v x)
    rw [dist_zero_left,dist_zero_left,norm_smul,unit x x.property,mul_one,Real.norm_eq_abs,abs_of_pos (hD.trans_le (theta x x.property).1)] at u
    linarith only [u,near x,(theta x x.property).2,hα]
  have vcoord (x : S) (i : Fin s) : ((r x i):ℝ) ≤ ‖v x‖ := by
    rw [EuclideanSpace.norm_eq]
    apply le_sqrt_of_sq_le
    exact (Finset.single_le_sum (f:=fun j => ‖v x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans'
      (by simp [v,Real.norm_eq_abs])
  let code (x : S) (i : Fin s) : Fin (B+1) := ⟨(r x i).toNat,by
    have h : ((r x i):ℝ)≤B := (vcoord x i).trans ((rad x).trans (Nat.le_ceil _))
    have h' : r x i≤(B:ℤ) := by exact_mod_cast h
    omega⟩
  have coord (x : S) (i : Fin s) : ((code x i).val:ℝ)=(r x i:ℝ) := by
    change (((r x i).toNat:ℕ):ℝ)=(r x i:ℝ)
    exact_mod_cast Int.toNat_of_nonneg (non x i)
  let L := Finset.univ.filter fun p => ∃ x : S, code x=p
  have l (p : L) : ∃ x:S, code x=p.val := (mem_filter.mp p.property).2
  choose rep eqn using l
  let T := L.attach.image (fun p => (rep p).val)
  refine ⟨T,?_,?_,?_⟩
  · rintro y hy
    obtain ⟨p,_,rfl⟩ := mem_image.mp hy
    exact (rep p).property
  · have cT : T.card≤L.card := card_image_le.trans_eq card_attach
    have total (x : S) : (∑ i, ((code x i).val:ℝ))≤ s*(3*D/sqrt s) := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin s => (1:ℝ)) (fun i => v x i)
      simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
      rw [show sqrt (∑ i, (v x i)^2)=‖v x‖ by simp [EuclideanSpace.norm_eq,Real.norm_eq_abs]] at h
      simp_rw [coord]
      apply (h.trans (mul_le_mul_of_nonneg_left (rad x) ss.le)).trans_eq
      field_simp
      nlinarith only [congrArg (fun t : ℝ => 3*D*t) (sq_sqrt (Nat.cast_nonneg s))]
    apply (by exact_mod_cast cT : (T.card:ℝ) ≤ L.card).trans
    apply code_count L (by positivity)
    intro p hp
    obtain ⟨x,rfl⟩ := (mem_filter.mp hp).2
    exact total x
  · intro x hx
    let z : S := ⟨x,hx⟩
    let p : L := ⟨code z,mem_filter.mpr ⟨mem_univ _,z,rfl⟩⟩
    let y := rep p
    have idn : v y=v z := by
      ext i
      change (r y i:ℝ)=(r z i:ℝ)
      rw [←coord,←coord]
      exact congrArg (fun w : Fin s → Fin (B+1) => ((w i).val:ℝ)) (eqn p)
    refine ⟨y.val,mem_image.mpr ⟨p,mem_attach _ _,rfl⟩,?_⟩
    apply same_code (unit x hx) (unit y y.property) hD (theta z hx).1 (theta y y.property).1 (near z)
    rw [←idn]
    exact near y

end GameUniqueness.LatticeShellNet
