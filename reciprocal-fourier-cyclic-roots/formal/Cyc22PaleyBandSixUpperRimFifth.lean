module

public import Cyc22PaleyBandSixUpperRimSecond
public import Cyc22PaleyBandSixUpperTieFifth

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → short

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

namespace Rim

open Tied

variable {M P : Keys} {s A B b c d : F} {f g : Tape}

/-- Even quartic obstruction in the displacement and panel coefficients. -/
abbrev obstruction (s A B : F) :=
  -6*s^4 + (8+14*A)*s^2 - 2*A^2 + A + 5*B - 5

/-- Keep the non-centred coefficient at every stage, including
the term in the sixth power. -/
theorem fifth_obstruction (j : SignedSix P s A B) (v : Initial f s A B)
    (h : FiveLaw P short 0 0 0 0 d f g) (hd : d ≠ 0) :
    obstruction s A B = 0 := by
  obtain ⟨h₅,h₆,h₇,h₈,h₉⟩ := fifth_row h
  have e := (project j h 5 (by decide) (by decide)).c5
  apply mul_left_cancel₀ (mul_ne_zero hd v.lead)
  rw [mul_zero]
  calc
    _ = 2*r5 (-s) (A-1) (2*s) (B-A) f 5 -
        d*(2*f 0 0-(B-1-A)*f 0 4) := by
      simp only [r5,u6,u7,u8,u9,h₅,h₆,h₇,h₈,h₉,v.terms.one,v.terms.two,
        v.terms.three,obstruction]
      ring
    _ = 0 := by rw [e,v.base]; ring

/-- Constant term expression in the rim coefficient equations. -/
abbrev constantTerm (s A : F) :=
  9*(6*s^4-(8+14*A)*s^2+2*A^2-A+5)

theorem prescribed (h : obstruction s A B = 0) : B = constantTerm s A := by
  calc
    _ = 9*5*B := by rw [show (9:F)*5 = 1 by decide,one_mul]
    _ = constantTerm s A + 9*obstruction s A B := by rw [constantTerm,obstruction]; ring
    _ = _ := by rw [h,mul_zero,add_zero]

theorem paley_prescribed (hm : M.card = 5) (x : Quintic M 0 0 b c d)
    (j : SignedSix P s A B) (v : Initial f s A B) (h : FiveLaw P short 0 0 b c d f g) :
    B = constantTerm s A := by
  obtain ⟨rfl,rfl,hd⟩ := pure hm x
  apply prescribed
  apply fifth_obstruction j v h
  intro e
  rw [e,zero_pow (by decide : 2 ≠ 0)] at hd
  exact zero_ne_one hd

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
