module

public import Cyc22PaleySevenFiveFreeWitness
public import Cyc22PaleySevenFiveMiddleWitness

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

/-- Choice of one of the two four-residue arms. -/
abbrev arm (c : Bool) : Keys :=
  if c then {0,1,2,-3} else {2,5,-4,-3}

theorem red_as_image (c : Bool) (z l : F) : red c z l = liftRows z l (arm c) := by
  cases c <;> simp [red,arm,liftRows,sub_eq_add_neg]

theorem arm_hit (q : C22ProjectiveRoot) {g : F} (hg : g ≠ 0)
    (b : Bool) {r : F} (hr : r ∈ arm b) :
    majorAt q g b r + minorAt q g r = 0 := by
  cases b
  · change r ∈ ({2,5,-4,-3} : Keys) at hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact apart2 q hg
    · exact apart5 q hg
    · rw [major_neg,minor_neg,← sub_eq_add_neg]
      exact apart4 q hg
    rw [major_neg,minor_neg,← sub_eq_add_neg]
    exact apart3 q hg
  change r ∈ ({0,1,2,-3} : Keys) at hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [centre0,minor_zero,add_zero]
  · exact centre1 q hg
  · exact centre2 q hg
  rw [major_neg,minor_neg,← sub_eq_add_neg]
  exact centre3 q hg

theorem reflected_hit (q : C22ProjectiveRoot) {g : F} (hg : g ≠ 0)
    (b : Bool) {r : F} (hr : r ∈ arm b) :
    majorAt q g b (-r) - minorAt q g (-r) = 0 := by
  rw [major_neg,minor_neg,sub_neg_eq_add]
  exact arm_hit q hg b hr

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
