module

public import Cyc22PaleySevenFiveOrdered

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

/-- A supported inverse under the exact row pullback. Outside R set
the coefficient to zero, not to an arbitrary continuation. -/
abbrev install (q : C22ProjectiveRoot) (y d z : F) (R : Keys) (a : Signal) : Signal :=
  fun x => if (x-y)/d ∈ R then a ((x-y)/d) / capWave q (z*x) else 0

theorem onRows (q : C22ProjectiveRoot) (y z : F) {d : F} (hd : d ≠ 0)
    (R : Keys) (a : Signal) : Within (liftRows y d R) (install q y d z R a) := by
  intro x hx
  by_cases h : (x-y)/d ∈ R
  · refine Finset.mem_image.mpr ⟨(x-y)/d,h,?_⟩
    rw [div_mul_cancel₀ _ hd]
    ring
  exact (hx (by rw [install,ite_eq_right h])).elim

theorem pulled (q : C22ProjectiveRoot) (y z : F) {d : F} (hd : d ≠ 0)
    (R : Keys) (a : Signal) {x : F} (hx : x ∈ R) :
    pull q y d z (install q y d z R a) x = a x := by
  have e : (y+x*d-y)/d = x := by rw [add_sub_cancel_left,mul_div_cancel_right₀ _ hd]
  rw [pull,install,e,ite_eq_left hx,div_mul_cancel₀ _ (capWave_ne _ _)]

theorem onSite (q : C22ProjectiveRoot) (y z : F) {d : F} (hd : d ≠ 0)
    (R : Keys) (a : Signal) (l r : F) :
    ft q (install q y d z R a) (z+r*l) =
      capWave q (r*l*y) * spread q (d*l) R a r := by
  rw [expand_ft z l r hd (onRows q y z hd R a)]
  apply congrArg (fun u : ℂ => capWave q (r*l*y) * u)
  unfold spread
  exact Finset.sum_congr rfl fun x hx => by rw [pulled q y z hd R a hx]

/-- Single major signal assembled from the odd wave and the chosen coefficients. -/
abbrev mono (q : C22ProjectiveRoot) (g : F) (b : Bool) : Signal := fun x =>
  oddWave q g 1 * (if x = 0 then coef0 b (evenWave q g 1)
    else if x = 1 ∨ x = -1 then coef1 b (evenWave q g 1) else coef2 b (evenWave q g 1))

/-- Signal taking eleven at one and minus eleven elsewhere. -/
abbrev duo : Signal := fun x => if x = 1 then 11 else -11

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
