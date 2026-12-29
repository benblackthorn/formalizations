module

public import Cyc22DigitsLabelCentralFlatJetDuoCarryZero
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming rootProduct → rootOf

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

theorem root_four (m : Duo u v h k N) (x : F) :
    rootOf {u,v,h,k} x = fourRoot u v h k x := by
  rw [rootOf,Finset.prod_insert (show u ∉ ({v,h,k} : Keys) by simp [m.uv,m.uh,m.uk]),
    Finset.prod_insert (show v ∉ ({h,k} : Keys) by simp [m.vh,m.vk]),
    Finset.prod_insert (show h ∉ ({k} : Keys) by simp [m.hk]),Finset.prod_singleton]
  unfold fourRoot
  ring

/-- Six times the lens expression at the specified negative shift parameters. -/
abbrev aperture (f : F → F) := 6 * lens shiftNeg 9 2 10 1 f

theorem aperture_zero (m : Duo u v h k shiftNeg)
    (hl : ({u,v,h,k} : Keys) = shiftMarked) {g : Rate}
    (he : duoRate shiftNeg u v h k g = 0) :
    aperture (sliceRate u v h k g) = 0 := by
  have hw : fourRoot 9 2 10 1 = fourRoot u v h k := by
    funext x
    rw [← root_four delayed_aperture.1,← root_four m,hl,
      show ({9,2,10,1} : Keys) = shiftMarked by decide]
  have hs := lens_read m he
  unfold lens at hs
  rw [aperture,lens,hw,hs,mul_zero]

theorem aperture_powers :
    aperture (fun x => x^0) = 0 ∧ aperture (fun x => x^1) = 0 ∧
    aperture (fun x => x^2) = 1 ∧ aperture (fun x => x^3) = 0 ∧
    aperture (fun x => x^4) = 3 := by
  obtain ⟨_,_,a,b,c,d,e⟩ := delayed_aperture
  have h (i : ℕ) (hi : i ≤ 5) :
      aperture (fun x => x^i) = 6*(-2*singletonMoment shiftNeg 9 2 10 1 i) :=
    congrArg ((6 : F)*·) (lens_pow shiftNeg 9 2 10 1 hi)
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),
    a,b,c,d,e]
  decide

theorem aperture_eval (a b c d e : F) :
    aperture (fun x => a+b*x+c*x^2+d*x^3+e*x^4) = c+3*e := by
  obtain ⟨p,q,r,s,t⟩ := aperture_powers
  calc
    _ = a*aperture (fun x => x^0)+b*aperture (fun x => x^1)+c*aperture (fun x => x^2)+
        d*aperture (fun x => x^3)+e*aperture (fun x => x^4) := by
      simp only [aperture,lens,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [p,q,r,s,t]; ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
