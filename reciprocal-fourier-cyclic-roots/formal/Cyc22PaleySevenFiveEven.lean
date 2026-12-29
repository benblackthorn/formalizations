module

public import Cyc22PaleySevenFivePlacement

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- Sum of the two character values at opposite residues. -/
abbrev evenWave (q : C22ProjectiveRoot) (g r : F) := chi q g r + chi q g (-r)
/-- Difference of the two character values at opposite residues. -/
abbrev oddWave (q : C22ProjectiveRoot) (g r : F) := chi q g r - chi q g (-r)
/-- Explicit monic quintic used for the even wave parameter. -/
abbrev quintic (x : ℂ) := x^5+x^4-4*x^3-3*x^2+3*x+1

variable (q : C22ProjectiveRoot) (g : F)

theorem even_neg (r : F) : evenWave q g (-r) = evenWave q g r := by
  rw [evenWave,evenWave,neg_neg,add_comm]

theorem odd_neg (r : F) : oddWave q g (-r) = -oddWave q g r := by
  rw [oddWave,oddWave,neg_neg,neg_sub]

theorem even_zero : evenWave q g 0 = 2 := by
  rw [evenWave,neg_zero,chi_zero,one_add_one_eq_two]

theorem odd_zero : oddWave q g 0 = 0 := by
  rw [oddWave,neg_zero,sub_self]

theorem even_next (r : F) :
    evenWave q g (r+1) = evenWave q g 1 * evenWave q g r - evenWave q g (r-1) := by
  simp only [evenWave,sub_eq_add_neg,neg_neg,chi_add,
    show ∀ x y : F, -(x+y) = -x + -y by intros; ring]
  ring

theorem odd_next (r : F) :
    oddWave q g (r+1) = evenWave q g 1 * oddWave q g r - oddWave q g (r-1) := by
  simp only [evenWave,oddWave,sub_eq_add_neg,neg_neg,chi_add,
    show ∀ x y : F, -(x+y) = -x + -y by intros; ring]
  ring

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
