module

public import Cyc22PaleySixFieldMix

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem read_add (u : List F) (f g : F → F) :
    readAt (fun x => f x + g x) u = readAt f u + readAt g u := by
  induction u with
  | nil => simp [readAt]
  | cons x t ih => rw [readAt,ih,readAt,readAt]; ring

theorem view_add (u v : List F) (f g : F → F → F) :
    view u v (fun x y => f x y + g x y) = view u v f + view u v g := by
  simp only [view,read_add]

theorem view_left (u v : List F) (c : F) (f : F → F → F) :
    view u v (fun x y => c * f x y) = c * view u v f := by
  simp only [view,read_left]

theorem jet_append (n : ℕ) (u v : List F) : jet n (u ++ v) = jet n u + jet n v :=
  read_append _ _ _

theorem jet_mix_two (v u : List F) :
    jet 2 (mix v u) =
      jet 2 u * jet 0 v + 2 * (jet 1 u * jet 1 v) + jet 0 u * jet 2 v := by
  have h (x y : F) : (x+y)^2 = x^2*y^0 + 2*(x^1*y^1) + x^0*y^2 := by ring
  simp only [jet,read_mix,h,view_add,view_left,view_product]

theorem jet_mix_four (v u : List F) :
    jet 4 (mix v u) =
      jet 4 u * jet 0 v + 4 * (jet 3 u * jet 1 v) + 6 * (jet 2 u * jet 2 v) +
      4 * (jet 1 u * jet 3 v) + jet 0 u * jet 4 v := by
  have h (x y : F) : (x+y)^4 =
      x^4*y^0 + 4*(x^3*y^1) + 6*(x^2*y^2) + 4*(x^1*y^3) + x^0*y^4 := by ring
  simp only [jet,read_mix,h,view_add,view_left,view_product]

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
