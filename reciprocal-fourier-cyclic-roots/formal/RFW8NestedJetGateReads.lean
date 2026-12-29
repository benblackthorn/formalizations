module

public import RFW8NestedJetAlgebra
import Mathlib.Tactic.Ring

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace RF.Central11.W8Nested

theorem relative_two_read (a b c d t x z h : K) :
    relativeDiff ⟨0,a,b,c,d⟩ t x z h 2 = -4*t*a+3*h := by
  simp [relativeDiff,T,H,oneTerm,remAt,remFive,nextRem,appended]; grind only

theorem relative_three_read (a b c d t x z h : K) :
    relativeDiff ⟨0,a,b,c,d⟩ t x z h 3 = b*(4*t^2+5*x+2) := by
  simp [relativeDiff,T,H,oneTerm,remAt,remFive,nextRem,appended]; grind only

/-- Symmetric quintic data with vanishing odd elementary coefficients. -/
@[expose] def symCode (i : Fin 5) : FiveCode := ⟨0,symP2 i,0,symP4 i,0⟩

/-- Distinguished residue for each symmetric case. -/
@[expose] def symPivot (i : Fin 5) : K :=
  match i.val with
  | 0 => -3
  | 1 => 2
  | 2 => -1
  | 3 => 2
  | _ => -5

theorem sym_pivot_nonzero (i : Fin 5) : symPivot i ≠ 0 := by
  fin_cases i <;> decide

/-- Actual polynomial identity from the normalized exponent groups:
the fifth variable z is forced linearly by relative order four. -/
theorem sym_relative_four_read (i : Fin 5) (t x z : K) :
    relativeDiff (symCode i) t x z (5*t*symP2 i) 4 =
      t*symPivot i*(z-symD4 i (t*t) x) := by
  fin_cases i <;>
    simp [symCode,symP2,symP4,symPivot,symD4,relativeDiff,T,H,oneTerm,
      twoTerm,twoMinor,remAt,remFive,nextRem,appended] <;> grind only

/-- Relative order six after eliminating the exact order-four variable. -/
theorem sym_relative_six_read (i : Fin 5) (t x : K) :
    relativeDiff (symCode i) t x (symD4 i (t*t) x) (5*t*symP2 i) 6 =
      t*symGate6 i (t*t) x := by
  fin_cases i <;>
    simp [symCode,symP2,symP4,symD4,symGate6,relativeDiff,T,H,oneTerm,
      twoTerm,twoMinor,remAt,remFive,nextRem,appended] <;> grind only

theorem progression_relative_four_read (t x z : K) :
    relativeDiff ⟨0,2,0,9,0⟩ t x z (-t) 4 = -5*t*z := by
  simp [relativeDiff,T,H,oneTerm,twoTerm,twoMinor,remAt,remFive,
    nextRem,appended]; grind only

/-- The three asymmetric types. The sign-reflected row is covered by
the same displayed polynomial identities with the odd coefficients
negated; both signs must satisfy the corresponding zero equations. -/
theorem asym6_relative_four_read (t x z : K) :
    relativeDiff ⟨0,6,3,10,0⟩ t x z (5*t*6) 4 =
      t*(-5)*(z-(3*(t*t)-2)) := by
  simp [relativeDiff,T,H,oneTerm,twoTerm,twoMinor,remAt,remFive,
    nextRem,appended]; grind only

theorem asym6_relative_five_read (t : K) :
    relativeDiff ⟨0,6,3,10,0⟩ t (8*(t*t)+4) (3*(t*t)-2) (5*t*6) 5 =
      -4*(t*t)^2+5*(t*t)+4 := by
  simp [relativeDiff,T,H,oneTerm,twoTerm,twoMinor,remAt,remFive,
    nextRem,appended]; grind only

theorem asym6_relative_six_read (t : K) :
    relativeDiff ⟨0,6,3,10,0⟩ t (8*(t*t)+4) (3*(t*t)-2) (5*t*6) 6 =
      t*(-4*(t*t)^2+5*(t*t)-4) := by
  simp [relativeDiff,T,H,oneTerm,twoTerm,twoMinor,remAt,remFive,
    nextRem,appended]; grind only

theorem asym7_relative_four_read (t x z : K) :
    relativeDiff ⟨0,7,7,10,3⟩ t x z (5*t*7) 4 = t*(-x+t*t) := by
  simp [relativeDiff,T,H,oneTerm,twoTerm,twoMinor,remAt,remFive,
    nextRem,appended]; grind only

theorem asym7_relative_six_read (t x z : K) :
    relativeDiff ⟨0,7,7,10,3⟩ t x z (5*t*7) 6 =
      t*(-3*x^2-4*x*(t*t)-x*z+3*x-5*(t*t)*z+4*(t*t)+2*z) := by
  simp [relativeDiff,T,H,oneTerm,twoTerm,twoMinor,remAt,remFive,
    nextRem,appended]; grind only

theorem asym9_relative_four_read (t x z : K) :
    relativeDiff ⟨0,9,3,7,7⟩ t x z (5*t*9) 4 =
      t*(-5)*(z-(-x+4*(t*t)+2)) := by
  simp [relativeDiff,T,H,oneTerm,twoTerm,twoMinor,remAt,remFive,
    nextRem,appended]; grind only

theorem asym9_relative_five_read (t : K) :
    relativeDiff ⟨0,9,3,7,7⟩ t (8*(t*t)+4)
      (-(8*(t*t)+4)+4*(t*t)+2) (5*t*9) 5 =
      4*(t*t)^2+2*(t*t) := by
  simp [relativeDiff,T,H,oneTerm,twoTerm,twoMinor,remAt,remFive,
    nextRem,appended]; grind only

end RF.Central11.W8Nested
