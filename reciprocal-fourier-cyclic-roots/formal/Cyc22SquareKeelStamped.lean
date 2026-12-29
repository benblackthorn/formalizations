module

public import Cyc22SquareKeelJointLabels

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

/-- Pair of half frames and one of six plain entries. -/
abbrev Base := HalfFrame × HalfFrame × Fin 6
/-- Half frame and full frame with one of fifteen pinned entries. -/
abbrev Cap := HalfFrame × FullFrame × Fin 15

/-- Cell produced by the plain table and the two half frames. -/
@[expose] def ink (p : Base) : Cell :=
  issue p.1 p.2.1.1 (halfMap p.2.1) (plain p.2.2).1 (plain p.2.2).2

/-- Cell produced by the pinned table and the two frame choices. -/
@[expose] def pin (p : Cap) : Cell :=
  issue p.1 p.2.1.1 (fullMap p.2.1) (pinned p.2.2).1 (pinned p.2.2).2

/-- Set of cells obtained from the six plain entries. -/
@[expose] def sheets : Finset Cell := Finset.univ.image ink
/-- Set of cells obtained from the fifteen pinned entries. -/
@[expose] def pins : Finset Cell := Finset.univ.image pin

theorem ink_injective : Function.Injective ink := by
  rintro ⟨x,y,i⟩ ⟨z,w,j⟩ e
  obtain ⟨a,t⟩ := plain_data i
  obtain ⟨b,u⟩ := plain_data j
  obtain ⟨l,k⟩ := front_identical (x:=x) (y:=z) t u (congrArg Prod.fst e)
  obtain ⟨r,m,n⟩ := open_inverse (x:=y) (y:=w) a b (plain_shape i) (plain_shape j)
    (congrArg Prod.snd e)
  have ij := plain_unique i j (Prod.ext m (Prod.ext n k))
  exact Prod.ext l (Prod.ext r ij)

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
