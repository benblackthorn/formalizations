module

public import RFW8NestedJetGateReads
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace RF.Central11.W8Nested

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- All seven retained relative coefficients. This is an algebraic
property, not a new claim of actual determinant vanishing. -/
@[expose] def RelativeZero (u : FiveCode) (t x z h : K) : Prop :=
  ∀ r : Fin 7, relativeDiff u t x z h r.val = 0

theorem center_h_from_two (a b c d t x z h : K)
    (hz : RelativeZero ⟨0,a,b,c,d⟩ t x z h) : h=5*t*a := by
  have g := hz (2 : Fin 7)
  change relativeDiff ⟨0,a,b,c,d⟩ t x z h 2=0 at g
  rw [relative_two_read] at g
  calc
    h = 4*(-4*t*a+3*h)+5*t*a := by grind only
    _ = _ := by rw [g,mul_zero,zero_add]

theorem nonsymmetric_d2_from_three (a b c d t x z h : K)
    (hn : b≠0) (hz : RelativeZero ⟨0,a,b,c,d⟩ t x z h) :
    x=8*t^2+4 := by
  have g := hz (3 : Fin 7)
  change relativeDiff ⟨0,a,b,c,d⟩ t x z h 3=0 at g
  rw [relative_three_read] at g
  have e := (mul_eq_zero.mp g).resolve_left hn
  calc
    x = 9*(4*t^2+5*x+2)+(8*t^2+4) := by grind only
    _ = _ := by rw [e,mul_zero,zero_add]

/-- Complete scalar receiver for nonzero t and the five symmetric
non-progression types. It consumes the actual relative zero equations. -/
theorem symmetric_from_relative (i : Fin 5) (t x z h : K)
    (ht : t≠0) (hz : RelativeZero (symCode i) t x z h)
    (valid : validRoots t x z h) :
    h=5*t*symP2 i ∧ z=symD4 i (t*t) x ∧ (t,x)∈symScalarSolutions i := by
  have hh := center_h_from_two (symP2 i) 0 (symP4 i) 0 t x z h hz
  have g := hz (4 : Fin 7)
  change relativeDiff (symCode i) t x z h 4=0 at g
  rw [hh,sym_relative_four_read] at g
  have ne : t*symPivot i≠0 := mul_ne_zero ht (sym_pivot_nonzero i)
  have he : z=symD4 i (t*t) x := sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left ne)
  have g6 := hz (6 : Fin 7)
  change relativeDiff (symCode i) t x z h 6=0 at g6
  rw [hh,he,sym_relative_six_read] at g6
  have e6 := (mul_eq_zero.mp g6).resolve_left ht
  have valid' : validRoots t x (symD4 i (t*t) x) (5*t*symP2 i) := by
    simpa only [he,hh] using valid
  exact ⟨hh,he,symmetric_scalar_necessary i t x ht e6 valid'⟩

/-- The nonzero progression code forces h=-t and d4=0. -/
theorem progression_from_relative (t x z h : K) (ht : t≠0)
    (hz : RelativeZero ⟨0,2,0,9,0⟩ t x z h) : h=-t ∧ z=0 := by
  have hh := center_h_from_two 2 0 9 0 t x z h hz
  have hh' : h=-t := by rw [hh]; grind only
  have g := hz (4 : Fin 7)
  change relativeDiff ⟨0,2,0,9,0⟩ t x z h 4=0 at g
  rw [hh',progression_relative_four_read] at g
  have ne : (-5:K)*t≠0 := mul_ne_zero (by decide) ht
  exact ⟨hh',(mul_eq_zero.mp g).resolve_left ne⟩

/-- The first nonsymmetric code with its displayed orientation. -/
theorem asym6_from_relative (t x z h : K) (ht : t≠0)
    (hz : RelativeZero ⟨0,6,3,10,0⟩ t x z h) : False := by
  have hh := center_h_from_two 6 3 10 0 t x z h hz
  have hx := nonsymmetric_d2_from_three 6 3 10 0 t x z h (by decide) hz
  have hx' : x=8*(t*t)+4 := by rw [hx,pow_two]
  have g := hz (4 : Fin 7)
  change relativeDiff ⟨0,6,3,10,0⟩ t x z h 4=0 at g
  rw [hh,asym6_relative_four_read] at g
  have ne : t*(-5:K)≠0 := mul_ne_zero ht (by decide)
  have he : z=3*(t*t)-2 := sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left ne)
  have g5 := hz (5 : Fin 7)
  change relativeDiff ⟨0,6,3,10,0⟩ t x z h 5=0 at g5
  rw [hh,hx',he,asym6_relative_five_read] at g5
  have g6 := hz (6 : Fin 7)
  change relativeDiff ⟨0,6,3,10,0⟩ t x z h 6=0 at g6
  rw [hh,hx',he,asym6_relative_six_read] at g6
  exact asym6_impossible (t*t) g5 ((mul_eq_zero.mp g6).resolve_left ht)

/-- The second nonsymmetric code forces a forbidden or nonsplit quartic. -/
theorem asym7_from_relative (t x z h : K) (ht : t≠0)
    (hz : RelativeZero ⟨0,7,7,10,3⟩ t x z h)
    (valid : validRoots t x z h) : False := by
  have hh := center_h_from_two 7 7 10 3 t x z h hz
  have hx := nonsymmetric_d2_from_three 7 7 10 3 t x z h (by decide) hz
  have hx' : x=8*(t*t)+4 := by rw [hx,pow_two]
  have g := hz (4 : Fin 7)
  change relativeDiff ⟨0,7,7,10,3⟩ t x z h 4=0 at g
  rw [hh,asym7_relative_four_read] at g
  have e := (mul_eq_zero.mp g).resolve_left ht
  have eq : x=t*t := by
    calc x = t*t-(-x+t*t) := by ring
         _ = _ := by rw [e,sub_zero]
  have w : t*t=1 := by
    calc
      t*t = 3*((t*t)-(8*(t*t)+4))+1 := by grind only
      _ = 1 := by rw [← hx',eq,sub_self,mul_zero,zero_add]
  have xo : x=1 := eq.trans w
  have hh' : h=2*t := by rw [hh]; grind only
  have g6 := hz (6 : Fin 7)
  change relativeDiff ⟨0,7,7,10,3⟩ t x z h 6=0 at g6
  rw [hh,asym7_relative_six_read] at g6
  have e6 := (mul_eq_zero.mp g6).resolve_left ht
  rw [xo,w] at e6
  have ez : z=0 := by
    calc
      z = 8*(-3*(1:K)^2-4*1*1-1*z+3*1-5*1*z+4*1+2*z) := by grind only
      _ = 0 := by rw [e6,mul_zero]
  have valid' : validRoots t 1 0 (2*t) := by
    simpa only [xo,ez,hh'] using valid
  exact asym7_impossible t w valid'

/-- Exactly the two nonzero t signs remain for the third asymmetric code. -/
theorem asym9_from_relative (t x z h : K) (ht : t≠0)
    (hz : RelativeZero ⟨0,9,3,7,7⟩ t x z h) :
    (t=4 ∨ t=7) ∧ h=t ∧ x=0 ∧ z=0 := by
  have hh := center_h_from_two 9 3 7 7 t x z h hz
  have hx := nonsymmetric_d2_from_three 9 3 7 7 t x z h (by decide) hz
  have hx' : x=8*(t*t)+4 := by rw [hx,pow_two]
  have g := hz (4 : Fin 7)
  change relativeDiff ⟨0,9,3,7,7⟩ t x z h 4=0 at g
  rw [hh,asym9_relative_four_read] at g
  have ne : t*(-5:K)≠0 := mul_ne_zero ht (by decide)
  have he : z=-x+4*(t*t)+2 := sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left ne)
  have g5 := hz (5 : Fin 7)
  change relativeDiff ⟨0,9,3,7,7⟩ t x z h 5=0 at g5
  rw [hh,he,hx',asym9_relative_five_read] at g5
  have cases' := asym9_scalar_necessary t g5 ht
  have hh' : h=t := by rw [hh]; grind only
  refine ⟨cases',hh',?_,?_⟩
  · rcases cases' with e | e <;> rw [hx',e] <;> decide
  · rcases cases' with e | e <;> rw [he,hx',e] <;> decide

end RF.Central11.W8Nested
