module

public import Cyc22DigitsLabelCentralFlatOneSlice
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem sector_one (q : C22ProjectiveRoot) : SectorCheck q 1 := by
  intro f w
  rw [one_table]
  have hb : Fintype.card Bool = 2 := by decide
  simp only [one_parities,Finset.sum_const,Finset.card_univ,hb,nsmul_eq_mul]
  change ((2 : ℕ) : ℤ)*(((2 : ℕ) : ℤ)*
      (110*(55*(17*f (0,0) + 3*f (1,0) + 6*f (2,1) + 14*w)))) =
    ((12+2+3)*24200)*f (0,0) + (3*24200)*f (1,0) + 0*f (0,1) +
      (6*24200)*f (2,1) + ((12+2)*24200)*w
  norm_num; ring

theorem after_one {q : C22ProjectiveRoot}
    (rest : ∀ i : Fin 8, i ≠ 0 → i ≠ 1 → SectorCheck q i) :
    FrontHistogram q ∧ FrontJoint q := by
  apply after_zero
  intro i h₀
  by_cases hi : i = 1
  · rw [hi]
    exact sector_one q
  exact rest i h₀ hi

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
