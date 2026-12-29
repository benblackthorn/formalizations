module

public import Cyc22SquareKeelSlits

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

/-- The two free columns are characters. Their alternating product
therefore needs two translations, rather than recursive products. -/
@[expose] def scan (i j a b : Key) (c : Coeff) : Coeff :=
  rotate (-a*i+ -b*j) c - rotate (-b*i+ -a*j) c

/-- Cyclic three-term sum of scans against a coefficient row. -/
@[expose] def cycle (i j : Key) (F : Key → Coeff) (a b z : Key) : Coeff :=
  scan i j a b (F z) + scan i j b z (F a) + scan i j z a (F b)

/-- Alternating convolution of the two integer test columns after cyclic elimination. -/
@[expose] def literal (P : Profile) (Z : FourSet) : Coeff :=
  let u := cycle P.i P.j (jetA P) Z.a Z.b
  let v := cycle P.i P.j (jetB P) Z.a Z.b
  times (u Z.c) (v Z.d) - times (u Z.d) (v Z.c)

section
variable {R : Type} [CommRing R] {f : Key → R}

theorem scan_mass (hf : Wave f) (i j a b : Key) (c : Coeff) :
    mass (scan i j a b c) f =
    wheel (fun z => f (-z*i)) (fun z => f (-z*j)) a b * mass c f := by
  rw [scan,mass_sub,mass_rotate hf,mass_rotate hf,hf.add,hf.add,wheel,sub_mul]

theorem cycle_mass (hf : Wave f) (i j : Key) (F : Key → Coeff) (a b z : Key) :
    mass (cycle i j F a b z) f =
    leg (fun x => f (-x*i)) (fun x => f (-x*j)) (fun x => mass (F x) f) a b z := by
  simp only [cycle,mass_plus,scan_mass hf,leg]
end

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
