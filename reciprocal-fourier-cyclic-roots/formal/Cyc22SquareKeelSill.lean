module

public import Cyc22SquareKeelBarsW05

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

/-- Two half frames and an index among eighty-four unmarked cases. -/
abbrev Sill := HalfFrame × HalfFrame × Fin 84
/-- Half frame, full frame and an index among thirty marked cases. -/
abbrev Spout := HalfFrame × FullFrame × Fin 30

/-- Cell obtained from the two half frames and the unmarked voucher. -/
@[expose] def traceDry (p : Sill) : Cell :=
  printPair p.1 p.2.1.1 (halfMap p.2.1) (dry p.2.2).1 (dry p.2.2).2

/-- Cell obtained from the half and full frames and the marked voucher. -/
@[expose] def traceWet (p : Spout) : Cell :=
  printPair p.1 p.2.1.1 (fullMap p.2.1) (wet p.2.2).1 (wet p.2.2).2

/-- Set of support pairs emitted by the unmarked vouchers. -/
@[expose] def sands : Finset Cell := Finset.univ.image traceDry
/-- Set of support pairs emitted by the marked vouchers. -/
@[expose] def ponds : Finset Cell := Finset.univ.image traceWet

theorem traceDry_injective : Function.Injective traceDry := by
  rintro ⟨x,y,i⟩ ⟨z,w,j⟩ e
  obtain ⟨a,t⟩ := dry_ok i
  obtain ⟨b,u⟩ := dry_ok j
  obtain ⟨l,k⟩ := front_identical (x:=x) (y:=z) t u (congrArg Prod.fst e)
  obtain ⟨r,m,n⟩ := vacant_pull (x:=y) (y:=w) a b (dry_side i) (dry_side j)
    (congrArg Prod.snd e)
  have ij := dry_unique i j (Prod.ext m (Prod.ext n k))
  exact Prod.ext l (Prod.ext r ij)

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
