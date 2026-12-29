module

public import Cyc22PaleyBandSevenSingleConstant

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Quadratic formula for the second symmetric parameter. -/
abbrev qOf (A p : F) := 7*p^2+5*A
/-- Cubic formula for the third symmetric parameter. -/
abbrev rOf (A B p : F) := 8*p^3+5*A*p+6*B

/-- Fourth-degree constraint on the sum parameter. -/
abbrev quart (A B C p : F) := 4*p^4+6*A*p^2+3*B*p+7*A^2+3*C
/-- Fifth-degree constraint on the sum parameter. -/
abbrev quint (A B C p : F) := p^5+6*A*p^3+5*B*p^2+(2*A^2+C)*p+4*A*B
/-- Cubic constraint combining the quartic weight coefficients. -/
abbrev cubic (A B C p : F) := 7*A*p^3+6*B*p^2+(A^2+C)*p+5*A*B

variable {A B C p q r : F}

theorem fixed_qr (h : quadDiff A p q = 0) (j : lineDiff A B p q r = 0) :
    q = qOf A p ∧ r = rOf A B p := by
  simp only [quadDiff,sq] at h
  have hq : q = qOf A p := by
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
    unfold qOf
    have char11 : (11 : F) = 0 := by decide
    linear_combination -h - (p^2+A)*char11
  refine ⟨hq,?_⟩
  apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
  simp only [lineDiff,lineP,sq,hq,qOf] at j
  unfold rOf
  have char11 : (11 : F) = 0 := by decide
  linear_combination j + (p^3+A*p-B)*char11

theorem quart_vanish (h : zeroTrace A B C p (qOf A p) (rOf A B p) = 0) :
    quart A B C p = 0 := by
  simp only [zeroTrace,s4,s2,qOf,rOf] at h
  unfold quart
  have char11 : (11 : F) = 0 := by decide
  linear_combination h - (9*p^4+11*A*p^2+2*B*p+3*A^2)*char11

theorem quint_vanish (h : diff2 A B C p (qOf A p) (rOf A B p) = 0) :
    quint A B C p = 0 := by
  simp only [diff2,cn,lineP,sq,qOf,rOf,d,e] at h
  unfold quint
  have char11 : (11 : F) = 0 := by decide
  linear_combination h +
    (3*p^5+6*A*p^3+3*A^2*p-5*B*p^2-5*A*B)*char11

theorem cubic_vanish (h : quart A B C p = 0) (j : quint A B C p = 0) :
    cubic A B C p = 0 := by
  unfold quart at h
  unfold quint at j
  unfold cubic
  have char11 : (11 : F) = 0 := by decide
  linear_combination 4*j - p*h - (A*p^3+B*p^2+A*B)*char11

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
