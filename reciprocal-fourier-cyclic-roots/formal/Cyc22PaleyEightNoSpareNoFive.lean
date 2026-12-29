module

public import Cyc22PaleyEightNoSpareLiftMoments

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

namespace FiveCut

theorem no_test {Y : Keys} {m : CentralFold.TripleJets.Labels} {t : QuadJets.Quartet} {h j : F}
    (s : Test Y m t h j) : False := by
  obtain ⟨a,b⟩ := start_coeff s.first
  have c := (start_coeff s.second).2
  have v : powerAt Y m 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr s.distinct)
    rw [sub_mul,b,c,sub_zero,mul_zero]
  exact opposing s a v (second_read s.first a v) (second_read s.second a v)
    (third_read s.first v) (third_read s.second v)

end FiveCut

/-- A positive 8×9 pair cannot have a 5+3 row split, even before
deleting the ten-column shadows. -/
theorem no_five {q : C22ProjectiveRoot} {U V : Shore}
    (p : (U,V) ∈ positiveSites q 8 9) : majority U ≠ 5 := by
  intro e
  obtain ⟨_,_,_,_,_,s⟩ := FiveCut.extract p e
  exact FiveCut.no_test s

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
