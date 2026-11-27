import MatrixGames.SmoothFiniteMinimax
import Mathlib.Probability.Variance

/-! Directional first and second derivatives for a finite soft min-max.
The only covariance contribution from different minimizing indices has
positive coefficient. -/
open Real MeasureTheory
open scoped BigOperators
namespace GameUniqueness.Gordon
open SmoothMinimax
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def zsum (b : ℝ) (x : I → ℝ) := ∑ i, exp (b*x i)
def weight (b : ℝ) (x : I → ℝ) (i : I) := exp (b*x i)/zsum b x
def avg (w x : I → ℝ) := ∑ i, w i*x i

private theorem zpos [Nonempty I] (b : ℝ) (x : I → ℝ) : 0 < zsum b x :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem weight_pos [Nonempty I] (b : ℝ) (x : I → ℝ) (i : I) : 0 < weight b x i :=
  div_pos (exp_pos _) (zpos ..)

private theorem avg_ratio (b : ℝ) (x v : I → ℝ) :
    avg (weight b x) v = (∑ i, exp (b*x i)*v i)/zsum b x := by
  simp only [avg,weight,div_mul_eq_mul_div,Finset.sum_div]

private theorem dexp {b t : ℝ} (x d : I → ℝ → ℝ) (dx : ∀ i, HasDerivAt (x i) (d i t) t) :
    HasDerivAt (fun t => zsum b (fun i => x i t))
      (b*(∑ i, exp (b*x i t)*d i t)) t := by
  have h := HasDerivAt.sum (u := Finset.univ) (fun i _ => ((dx i).const_mul b).exp)
  convert h using 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dsoft [Nonempty I] {b t : ℝ} (hb : b ≠ 0) (x d : I → ℝ → ℝ)
    (dx : ∀ i, HasDerivAt (x i) (d i t) t) :
    HasDerivAt (fun t => soft b (fun i => x i t))
      (avg (weight b (fun i => x i t)) (fun i => d i t)) t := by
  have hz := (zpos b (fun i => x i t)).ne'
  convert ((dexp x d dx).log hz).div_const b using 1
  rw [avg_ratio]
  field_simp
  ring

private theorem davg [Nonempty I] {b t : ℝ} (x d a : I → ℝ → ℝ)
    (dx : ∀ i, HasDerivAt (x i) (d i t) t) (dd : ∀ i, HasDerivAt (d i) (a i t) t) :
    let w := weight b (fun i => x i t)
    HasDerivAt (fun t => avg (weight b (fun i => x i t)) (fun i => d i t))
      (avg w (fun i => a i t) + b*(avg w (fun i => (d i t)^2) -
        (avg w (fun i => d i t))^2)) t := by
  intro w
  have hn := HasDerivAt.sum (u := Finset.univ) (fun i _ => (((dx i).const_mul b).exp).mul (dd i))
  have hz := (zpos b (fun i => x i t)).ne'
  have h := hn.div (dexp x d dx) hz
  dsimp only [w]
  simp_rw [avg_ratio]
  convert h using 1
  have he : (∑ i, (exp (b*x i t)*(b*d i t)*d i t + exp (b*x i t)*a i t)) =
      b*(∑ i, exp (b*x i t)*(d i t)^2) + ∑ i, exp (b*x i t)*a i t := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  field_simp
  ring

def innerW (b : ℝ) (x : I → J → ℝ) i := weight b (x i)
def outerW (a b : ℝ) (x : I → J → ℝ) := weight (-a) (fun i => soft b (x i))
def rowMean (b : ℝ) (x u : I → J → ℝ) i := avg (innerW b x i) (u i)
def gradient (a b : ℝ) (x u : I → J → ℝ) := avg (outerW a b x) (rowMean b x u)
def curvature (a b : ℝ) (x u : I → J → ℝ) :=
  b*avg (outerW a b x) (fun i => avg (innerW b x i) (fun j => (u i j)^2)) -
  (a+b)*avg (outerW a b x) (fun i => (rowMean b x u i)^2) + a*(gradient a b x u)^2

/-- The exact jet used by the Taylor estimate along an entire random
finite array, including correlated changes in different entries. -/
theorem minmax_jet [Nonempty I] [Nonempty J] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x u : I → J → ℝ) :
    let f := fun t => smoothMinMax a b (fun i j => x i j+u i j*t)
    deriv f 0 = gradient a b x u ∧ iteratedDeriv 2 f 0 = curvature a b x u := by
  intro f
  let X := fun i j (t:ℝ) => x i j+u i j*t
  let U := fun (i:I) (j:J) (_:ℝ) => u i j
  let Y := fun i t => soft b (fun j => X i j t)
  let D := fun i t => avg (weight b (fun j => X i j t)) (u i)
  let A := fun i t => b*(avg (weight b (fun j => X i j t)) (fun j => (u i j)^2)-(D i t)^2)
  have dx i j (t:ℝ) : HasDerivAt (X i j) (U i j t) t := by
    simpa [X,U] using (((hasDerivAt_id t).const_mul (u i j)).const_add (x i j))
  have dy i t : HasDerivAt (Y i) (D i t) t := dsoft hb.ne' (X i) (U i) (fun j => dx i j t)
  have dd i t : HasDerivAt (D i) (A i t) t := by
    have H := davg (b := b) (t := t) (X i) (U i) (fun _ _ => 0) (fun j => dx i j t)
      (fun j => hasDerivAt_const _ (u i j))
    simpa only [A,D,U,avg,mul_zero,Finset.sum_const_zero,zero_add] using H
  have gf (t : ℝ) : HasDerivAt f (avg (weight (-a) (fun i => Y i t)) (fun i => D i t)) t :=
    dsoft (neg_ne_zero.mpr ha.ne') Y D (fun i => dy i t)
  have gf' := funext fun t => (gf t).deriv
  have hh := (davg (b := -a) (t := 0) Y D A (fun i => dy i 0) (fun i => dd i 0)).deriv
  constructor
  · simpa [gradient,outerW,rowMean,innerW,Y,D,X] using (gf 0).deriv
  · rw [iteratedDeriv_succ,iteratedDeriv_one,gf',hh]
    simp only [A,D,Y,X,mul_zero,add_zero,curvature,gradient,outerW,rowMean,innerW]
    let w := weight (-a) (fun i => soft b (x i))
    let v := fun i => avg (weight b (x i)) (fun j => (u i j)^2)
    let z := fun i => avg (weight b (x i)) (u i)
    have e : avg w (fun i => b*(v i-(z i)^2)) = b*avg w v-b*avg w (fun i => (z i)^2) := by
      simp only [avg,Finset.mul_sum,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    change avg w (fun i => b*(v i-(z i)^2)) + -a*(avg w (fun i => (z i)^2)-(avg w z)^2) = _
    rw [e]
    change b*avg w v-b*avg w (fun i => (z i)^2) + -a*(avg w (fun i => (z i)^2)-(avg w z)^2) =
      b*avg w v-(a+b)*avg w (fun i => (z i)^2)+a*(avg w z)^2
    ring

end
end GameUniqueness.Gordon
