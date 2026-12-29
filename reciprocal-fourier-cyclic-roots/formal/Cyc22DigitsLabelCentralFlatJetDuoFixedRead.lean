module

public import Cyc22DigitsLabelCentralFlatJetDuoFixed

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

theorem fixed_phase (hm : mean y = 0) (t : Labels) (u v h k x : F) :
    driftPhase y t ![u,v,x] ![h,k,x] = -mean t*(h+k+x) := by
  rw [duo_phase,hm]
  ring

theorem fixed_two (hm : mean y = 0) (hs : u+v = -(h+k)) (t : Labels) :
    sliceRate u v h k (test 2 y t) =
      driftTwo (h+k) (u^2+v^2) (h^2+k^2) (mean t) (sqr y) (sqr t) := by
  funext x
  change 8*(driftPhase y t ![u,v,x] ![h,k,x])^2+
    quadratic y t ![u,v,x] ![h,k,x] = _
  rw [fixed_phase hm,quadratic,square_arc,square_arc,hs]

theorem fixed_three (hm : mean y = 0) (hs : u+v = -(h+k)) (t : Labels) :
    sliceRate u v h k (test 3 y t) =
      driftThree (h+k) (u^2+v^2) (h^2+k^2) (u^3+v^3) (h^3+k^3)
        (mean t) (sqr y) (sqr t) (cub y) (cub t) := by
  funext x
  change 40*(driftPhase y t ![u,v,x] ![h,k,x])^3+
    15*driftPhase y t ![u,v,x] ![h,k,x]*quadratic y t ![u,v,x] ![h,k,x]+
    6*cubic y t ![u,v,x] ![h,k,x] = _
  rw [fixed_phase hm,quadratic,cubic,square_arc,square_arc,cube_arc,cube_arc,hs]

theorem fixed_four (hm : mean y = 0) (hs : u+v = -(h+k)) (t : Labels) :
    sliceRate u v h k (finalTest y t) =
      driftFour (h+k) (u^2+v^2) (h^2+k^2) (u^3+v^3) (h^3+k^3)
        (mean t) (sqr y) (sqr t) (cub y) (cub t) := by
  funext x
  rw [sliceRate,finalTest,fixed_phase hm,cubic,square_arc,square_arc,cube_arc,cube_arc,hs]

theorem fixed_drift (hy : Clean y) (ht : Clean t) (hm : mean y = 0)
    (m : Duo u v h k shiftNeg) (hl : ({u,v,h,k} : Keys) = shiftMarked)
    (he : signedDuo shiftNeg y t u v h k = 0) :
    rawDrift (u^2+v^2) (h^2+k^2) ((h+k)^2) y t := by
  have hr := duo_tests hy ht he
  obtain ⟨hs,ha⟩ := duo_sum_fixed m hl
  rw [rawDrift,hm,sub_zero]
  apply bracket_system (h+k) _ _ (u^3+v^3) (h^3+k^3) _ _ _ _ _ ha
  · rw [← fixed_two hm hs]
    exact aperture_zero m hl (hr 2)
  · rw [← fixed_three hm hs]
    exact aperture_zero m hl (hr 3)
  rw [← fixed_four hm hs]
  exact aperture_zero m hl (duo_final hy ht he)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
