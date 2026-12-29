module

public import Cyc22PaleySevenFiveTap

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

variable {q : C22ProjectiveRoot} {g : F} {p : FiveFilter ℂ} {d : FiveFilter Pulse}

theorem Drives.fixed {w : F → ℂ} {e : F → Pulse} (h : Drives q g p d)
    (v : ∀ t, Represents q g (w t) (e t)) :
    Represents q g (firstBlock p w) (firstBlock d e) ∧
      Represents q g (secondBlock p w) (secondBlock d e) := by
  exact ⟨h.recur (v 2) (v 3).neg (v 4).neg (v 5) (v 6).neg (v 7),
    h.recur (v 3).neg (v 4).neg (v 5) (v 6).neg (v 7) (v 8)⟩

theorem Drives.free (h : Drives q g p d) :
    Represents q g (freeTest p (chi q g)) (freeTest d point) := by
  have a := h.fixed (point_rep q g)
  have b := h.fixed (w := opposite (chi q g)) (e := opposite point)
    (fun t => point_rep q g (-t))
  exact (a.1.mul b.2).sub (b.1.mul a.2)

theorem skew_rep (q : C22ProjectiveRoot) (g h t : F) :
    Represents q g (skew (chi q g) h t) (skew point h t) :=
  (point_rep q g (t-h)).sub (point_rep q g (-(t-h)))

theorem Drives.westward (k : Drives q g p d) (h : F) :
    Represents q g (west p (chi q g) h) (west d point h) := by
  have v := skew_rep q g h
  exact k.recur (v (-3)) (v (-2)).neg (v (-1)).neg (Represents.zero q g) (v 1) (v 2)

theorem Drives.middle (k : Drives q g p d) (h : F) :
    Represents q g (innerBlock p (chi q g) h) (innerBlock d point h) := by
  have v := skew_rep q g h
  exact k.recur (v (-2)).neg (v (-1)).neg (Represents.zero q g) (v 1) (v 2) (v 3).neg

theorem Drives.right (k : Drives q g p d) (h : F) :
    Represents q g (outerBlock p (chi q g) h) (outerBlock d point h) := by
  have v := skew_rep q g h
  exact k.recur (v (-1)).neg (Represents.zero q g) (v 1) (v 2) (v 3).neg
    (Represents.zero q g)

theorem Drives.endBlock (k : Drives q g p d) (h : F) :
    Represents q g (east p (chi q g) h) (east d point h) := by
  have v := skew_rep q g h
  exact k.recur (Represents.zero q g) (v 1) (v 2) (v 3).neg (Represents.zero q g)
    (Represents.zero q g)

theorem Drives.both (k : Drives q g p d) (h : F) :
    Represents q g (commonBlock p (chi q g) h) (commonBlock d point h) :=
  (k.n3.mul (k.westward h)).add (k.n2.mul (k.middle h))

theorem Drives.four (k : Drives q g p d) :
    Represents q g (closeFour p (chi q g)) (closeFour d point) :=
  (k.n3.mul (k.right 4)).add (k.n4.mul (k.middle 4))

theorem Drives.five (k : Drives q g p d) :
    Represents q g (closeFive p (chi q g)) (closeFive d point) :=
  (k.n3.mul ((k.n1.mul (k.right 5)).add (k.lead.mul (k.endBlock 5)))).add
    (((k.n1.mul k.n4).sub (k.lead.mul k.n5)).mul (k.middle 5))

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
