module

public import Cyc22PaleyBandSixUpperTieSite
public import Cyc22PaleyBandSixUpperTieRows

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Tied

/-- Monic polynomial on the six distinct column keys. The fifth
coefficient is retained for reuse when the sums need not cancel. -/
structure Six (V : Keys) (r a b c d e : F) : Prop where
  size : V.card = 6
  root : ∀ x ∈ V, x^6+r*x^5+a*x^4+b*x^3+c*x^2+d*x+e = 0

theorem combined {P N : Keys} {s A B C D : F} (h : SignedPair P N s A B C D) :
    Six (P ∪ N) 0 (A+C-s^2) (s*(A-C)-B-D) (A*C+s*(D-B)) (-(A*D+B*C)) (B*D) := by
  refine ⟨card_six h,?_⟩
  intro x hx
  calc
    _ = (x^3-s*x^2+A*x-B)*(x^3-(-s)*x^2+C*x-D) := by ring
    _ = 0 := by
      rcases Finset.mem_union.mp hx with hp|hn
      · rw [h.plus.root x hp,zero_mul]
      · rw [h.minus.root x hn,mul_zero]

variable (r a b c d e : F) (f : Tape) (j : ℕ)

/-- Elimination term at degree 9 in division of a tape row by the sextic. -/
abbrev u9 := f j 9
/-- Elimination term at degree 8 in division of a tape row by the sextic. -/
abbrev u8 := f j 8-r*u9 f j
/-- Elimination term at degree 7 in division of a tape row by the sextic. -/
abbrev u7 := f j 7-r*u8 r f j-a*u9 f j
/-- Elimination term at degree 6 in division of a tape row by the sextic. -/
abbrev u6 := f j 6-r*u7 r a f j-a*u8 r f j-b*u9 f j

/-- Coefficient at degree 5 after subtracting the sextic multiple from a tape row. -/
abbrev r5 := f j 5-r*u6 r a b f j-a*u7 r a f j-b*u8 r f j-c*u9 f j
/-- Coefficient at degree 4 after subtracting the sextic multiple from a tape row. -/
abbrev r4 := f j 4-a*u6 r a b f j-b*u7 r a f j-c*u8 r f j-d*u9 f j
/-- Coefficient at degree 3 after subtracting the sextic multiple from a tape row. -/
abbrev r3 := f j 3-b*u6 r a b f j-c*u7 r a f j-d*u8 r f j-e*u9 f j
/-- Coefficient at degree 2 after subtracting the sextic multiple from a tape row. -/
abbrev r2 := f j 2-c*u6 r a b f j-d*u7 r a f j-e*u8 r f j
/-- Coefficient at degree 1 after subtracting the sextic multiple from a tape row. -/
abbrev r1 := f j 1-d*u6 r a b f j-e*u7 r a f j
/-- Coefficient at degree 0 after subtracting the sextic multiple from a tape row. -/
abbrev r0 := f j 0-e*u6 r a b f j

/-- Ordinary division by the six-root monic polynomial, with all
four high coefficients computed from this very strip. -/
theorem reduction (x : F) :
    row f j x =
      r0 r a b e f j + r1 r a b d e f j*x + r2 r a b c d e f j*x^2 +
      r3 r a b c d e f j*x^3 + r4 r a b c d f j*x^4 + r5 r a b c f j*x^5 +
      (x^6+r*x^5+a*x^4+b*x^3+c*x^2+d*x+e) *
        (u6 r a b f j + u7 r a f j*x + u8 r f j*x^2 + u9 f j*x^3) := by
  simp only [row,r0,r1,r2,r3,r4,r5,u6,u7,u8,u9]
  ring

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
