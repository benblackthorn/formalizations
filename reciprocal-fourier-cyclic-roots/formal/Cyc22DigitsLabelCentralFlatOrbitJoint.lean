module

public import Cyc22DigitsLabelCentralFlatFirstMoment

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem reflected_not_clear {x t : F} (hne : x ≠ t)
    (he : stencil reflectedPuncture x = stencil reflectedPuncture t) :
    readAt reflectedPuncture x ≠ (0,0) := by
  classical
  have h := reflected_threshold ((reflected_eq hne).mp he).1
  intro hz
  have h₁ := congrArg Prod.snd hz
  simp only [readAt,h,or_true,ite_true] at h₁
  exact Nat.one_ne_zero h₁

variable {q : C22ProjectiveRoot} {u v y z s t : F} {N : Keys} {b c : Bool}

theorem complement_stencil (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (hm : (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1) :
    stencil (reflected (chart u v N)) (ruler s t y) =
      stencil (reflected (chart u v N)) (ruler s t z) := by
  have h := (marked_iff q b c m hst hyz).mp hm
  have e := (normalized_eq q m.apart.symm hst N y z).mp (complementary_offer m hst hyz h)
  rw [chart_compl m.apart] at e
  exact e

/-- The punctured and reflected charts have disjoint joint
contribution from any later all-live family: even the first
chart's all-live marginal is killed by its actual mate. -/
theorem orbit_no_joint (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (hm : (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1)
    (ho : chart u v N = punctured ∨ chart u v N = reflectedPuncture) :
    ¬Joint q (pairedRow b {s,t} {y,z},markedColumn c u v N) := by
  intro hj
  obtain ⟨h₀,h₁⟩ := (coefficient_joint b c m hst hyz hm).mp hj
  rcases ho with e|e
  · have he := complement_stencil m hst hyz hm
    rw [e] at he h₁
    exact reflected_not_clear ((ruler_inj hst).ne hyz) he h₁
  · have he := (coefficient_gate q b c m hst hyz).mp hm
    rw [e] at he h₀
    exact reflected_not_clear ((ruler_inj hyz).ne hst) he h₀

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
