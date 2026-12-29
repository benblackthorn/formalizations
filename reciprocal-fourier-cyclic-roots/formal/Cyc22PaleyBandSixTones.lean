module

public import Cyc22PaleyBandSixPeriod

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

namespace Residues

theorem six_tones (f : F → ℂ) (e : ℂ) :
    response f e 2 = -delta f ∧ response f e (-2) = -delta f ∧
    response f e 4 = delta f ∧ response f e (-4) = delta f ∧
    response f e 5 = e*delta f ∧ response f e (-5) = e*delta f := by
  obtain ⟨h₃,h₉,h₅,h₄,g₃,g₉,g₅,g₄⟩ := period_card f
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [response,delta,show (2:F)-1 = 1 by decide,show (2:F)+1 = 3 by decide,
      show (2:F)-3 = -1 by decide,show (2:F)+3 = 5 by decide,h₃,h₅]
    ring
  · rw [response,delta,show (-2:F)-1 = -3 by decide,show (-2:F)+1 = -1 by decide,
      show (-2:F)-3 = -5 by decide,show (-2:F)+3 = 1 by decide,g₃,g₅]
    ring
  · rw [response,delta,show (4:F)-1 = 3 by decide,show (4:F)+1 = 5 by decide,
      show (4:F)-3 = 1 by decide,show (4:F)+3 = -4 by decide,h₃,h₅,g₄]
    ring
  · rw [response,delta,show (-4:F)-1 = -5 by decide,show (-4:F)+1 = -3 by decide,
      show (-4:F)-3 = 4 by decide,show (-4:F)+3 = -1 by decide,g₅,g₃,h₄]
    ring
  · rw [response,delta,show (5:F)-1 = 4 by decide,show (5:F)+1 = -5 by decide,
      show (5:F)-3 = -9 by decide,show (5:F)+3 = -3 by decide,h₄,g₅,g₉,g₃]
    ring
  · rw [response,delta,show (-5:F)-1 = 5 by decide,show (-5:F)+1 = -4 by decide,
      show (-5:F)-3 = 3 by decide,show (-5:F)+3 = 9 by decide,h₅,g₄,h₃,h₉]
    ring

/-- Complex sign one or minus one selected by a Boolean. -/
@[expose] def sign : Bool → ℂ
  | false => 1
  | true => -1

/-- Field scale six or three for the main residue word. -/
@[expose] def scale : Bool → F
  | false => 6
  | true => 3

/-- Four high residues chosen according to the direction bit. -/
@[expose] def highs : Bool → Keys
  | false => {2,-2,3,-3}
  | true => {4,-4,5,-5}

theorem scale_ne : ∀ b, scale b ≠ 0 := by decide

end Residues

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
