module

public import Cyc22ZeroRepeatFrameMoments
public import Cyc22ZeroRepeatActualThreePairGrades
import Mathlib.Algebra.BigOperators.Fin

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Polynomial
open AdjFold.Twelve (opp)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open RF.CyclicRootRoles.At22.ZeroRepeat
attribute [local instance] primeFact

/-- The actual long e2 times the centered row e2, plus the actual short
bracket contribution. The omitted coordinate b is centered at o_C. -/
@[expose] def reducedLongShortTwo (A y b i j : K) : K :=
  A*(-b^2/2)+(y*(i-j))^2/6

private theorem grade_two_omitted_shape (A δ y x x' b : K) :
    reducedLongShortTwo A y b x x'+(δ*b)^2/2 =
      ((δ^2-A-y^2)/2)*b^2+
      (y^2*((x+x'+b)^2-4*(x*x'+x*b+x'*b))/6) +
      (y^2*(x+x'+b)/3)*b := by
  simp only [reducedLongShortTwo,div_eq_mul_inv,
    show (2 : K)⁻¹ = 6 from inv_eq_of_mul_eq_one_right (by decide),
      show (6 : K)⁻¹ = 2 from inv_eq_of_mul_eq_one_right (by decide),
    show (3 : K)⁻¹ = 4 from inv_eq_of_mul_eq_one_right (by decide)]
  ring_nf

/-- The three literal paired coefficients, after removal of their common
phase, force the grade-two equation on the same chosen opposite frame. -/
theorem grade_two_eq_of_frame_pair_sum {V : Shore}
    (hV : V ∈ ConstantColumns.columns)
    (beta : Fin 2) (hb : (keys V beta).card = 5)
    (sep : Disjoint (keys V beta) (keys V (opp beta)))
    (A δ y scale : K) (hscale : scale ≠ 0)
    (zero :
      let w := originalOppositeFrame hV
      (scale*w.keyWeight w.z)*
        (reducedLongShortTwo A y (w.z-w.o) w.x w.y+(δ*(w.z-w.o))^2/2) +
      (scale*w.keyWeight w.y)*
        (reducedLongShortTwo A y (w.y-w.o) w.x w.z+(δ*(w.y-w.o))^2/2) +
      (scale*w.keyWeight w.x)*
        (reducedLongShortTwo A y (w.x-w.o) w.y w.z+(δ*(w.x-w.o))^2/2) = 0) :
    A = δ^2-y^2 := by
  let w := originalOppositeFrame hV
  let x := w.x-w.o
  let b := w.y-w.o
  let c := w.z-w.o
  let s := x+b+c
  let p := x*b+x*c+b*c
  let U := (δ^2-A-y^2)/2
  let Q := y^2*(s^2-4*p)/6
  let L := y^2*s/3
  have fz : reducedLongShortTwo A y c w.x w.y+(δ*c)^2/2 = U*c^2+Q+L*c := by
    have e : w.x-w.y = x-b := by dsimp [x,b]; ring
    have eq : reducedLongShortTwo A y c w.x w.y = reducedLongShortTwo A y c x b := by
      simp only [reducedLongShortTwo,e]
    rw [eq,grade_two_omitted_shape]
  have fy : reducedLongShortTwo A y b w.x w.z+(δ*b)^2/2 = U*b^2+Q+L*b := by
    have e : w.x-w.z = x-c := by dsimp [x,c]; ring
    have eq : reducedLongShortTwo A y b w.x w.z = reducedLongShortTwo A y b x c := by
      simp only [reducedLongShortTwo,e]
    rw [eq,grade_two_omitted_shape]
    dsimp only [U,Q,L,s,p]
    ring
  have fx : reducedLongShortTwo A y x w.y w.z+(δ*x)^2/2 = U*x^2+Q+L*x := by
    have e : w.y-w.z = b-c := by dsimp [b,c]; ring
    have eq : reducedLongShortTwo A y x w.y w.z = reducedLongShortTwo A y x b c := by
      simp only [reducedLongShortTwo,e]
    rw [eq,grade_two_omitted_shape]
    dsimp only [U,Q,L,s,p]
    ring
  have m (r : ℕ) :
      w.keyWeight w.x*x^r+w.keyWeight w.y*b^r+w.keyWeight w.z*c^r = w.m r :=
    frame_weighted_moment hV beta hb sep r
  have m0 : w.keyWeight w.x+w.keyWeight w.y+w.keyWeight w.z = w.m 0 := by
    simpa only [pow_zero,mul_one] using m 0
  have m1 : w.keyWeight w.x*x+w.keyWeight w.y*b+w.keyWeight w.z*c = w.m 1 := by
    simpa only [pow_one] using m 1
  have e : scale*(U*w.m 2+Q*w.m 0+L*w.m 1) = 0 := by
    change (scale*w.keyWeight w.z)*(reducedLongShortTwo A y c w.x w.y+(δ*c)^2/2) +
      (scale*w.keyWeight w.y)*(reducedLongShortTwo A y b w.x w.z+(δ*b)^2/2) +
      (scale*w.keyWeight w.x)*(reducedLongShortTwo A y x w.y w.z+(δ*x)^2/2) = 0 at zero
    rw [fz,fy,fx] at zero
    rw [← m 2,← m0,← m1]
    linear_combination zero
  obtain ⟨M0,M1,M2,_,_⟩ := w.moments
  rw [M0,M1,M2,mul_zero,mul_zero,add_zero,add_zero] at e
  have hv0 : w.v ≠ 0 := by
    intro h
    have hv' : -2*w.eps = 0 := h
    exact w.scale_ne (by rw [hv',mul_zero])
  have zeroU : U = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hscale)).resolve_right hv0
  change (δ^2-A-y^2)/2 = 0 at zeroU
  rw [div_eq_mul_inv,show (2 : K)⁻¹ = 6 from inv_eq_of_mul_eq_one_right (by decide)] at zeroU
  have hchar : (12 : K)-1=0 := by decide
  linear_combination -(2 : K)*zeroU + (δ^2-A-y^2)*hchar

/-- Preferred consumer: use the actual OrderedThreeFrame low-coefficient
theorem, with its same-label leading and reduced-grade readbacks. -/
theorem actual_ordered_frame_grade_two
    {V : Shore} (hV : V ∈ ConstantColumns.columns)
    (beta : Fin 2) (hb : (keys V beta).card = 5)
    (sep : Disjoint (keys V beta) (keys V (opp beta)))
    (z : Fin 5 → K) (H : Fin 3 → K) (o δ y scale : K) (hscale : scale ≠ 0)
    (R : let w := originalOppositeFrame hV
      OrderedThreeFrame z H (![w.x,w.y,w.z] : Fin 3 → K) o w.o w.eps)
    (read_w : let w := originalOppositeFrame hV
      R.w y = ![scale*w.keyWeight w.z,scale*w.keyWeight w.y,scale*w.keyWeight w.x])
    (read_q : let w := originalOppositeFrame hV
      R.q₂ δ y =
        ![reducedLongShortTwo R.r.e2 y (w.z-w.o) w.x w.y+(δ*(w.z-w.o))^2/2,
          reducedLongShortTwo R.r.e2 y (w.y-w.o) w.x w.z+(δ*(w.y-w.o))^2/2,
          reducedLongShortTwo R.r.e2 y (w.x-w.o) w.y w.z+(δ*(w.x-w.o))^2/2])
    (zero :
      let w := originalOppositeFrame hV
      ∀ d < 16, (expPairedMainAfter z H (![w.x,w.y,w.z] : Fin 3 → K)
        (o+δ+y) (o+δ-y)).coeff d = 0) :
    R.r.e2 = δ^2-y^2 := by
  let w := originalOppositeFrame hV
  have src := (R.weighted_zeros δ y zero).2.2.1
  rw [show R.w y = _ from read_w,show R.q₂ δ y = _ from read_q,Fin.sum_univ_three] at src
  apply grade_two_eq_of_frame_pair_sum hV beta hb sep R.r.e2 δ y scale hscale
  exact src

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
