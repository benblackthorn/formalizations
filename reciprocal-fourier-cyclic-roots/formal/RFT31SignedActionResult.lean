module

public import RFT31SignedActionEquivalence
import RFT31Mod60Compare
import RFT31FifthSigned
import RFT31FifthComplete
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60

variable {X Y Z : Digits} {ζ : ℂ}

theorem matching (hζ : IsPrimitiveRoot ζ 60) (hx : Mod60.narrow X) (hy : Mod60.narrow Y) :
    direct X Y ↔ related (Further.source (raw ζ X)) (Further.source (raw ζ Y)) :=
  (direct_iff hζ X Y).trans
    (comparison (fifth hζ) (shortSigned (valid hζ hx)) (shortSigned (valid hζ hy))).2.2

theorem cleanRaw (hζ : IsPrimitiveRoot ζ 60) (hx : Mod60.narrow X) :
    clean (Further.source (raw ζ X)) :=
  shortClean (shortSigned (valid hζ hx))

theorem digitRefl (hx : Mod60.narrow X) : direct X X := by
  have hζ := Complex.isPrimitiveRoot_exp 60 (by decide)
  exact (matching hζ hx hx).mpr (relatedRefl (cleanRaw hζ hx))

theorem digitSymm (hx : Mod60.narrow X) (hy : Mod60.narrow Y)
    (h : direct X Y) : direct Y X := by
  have hζ := Complex.isPrimitiveRoot_exp 60 (by decide)
  exact (matching hζ hy hx).mpr
    (relatedSymm (cleanRaw hζ hx) ((matching hζ hx hy).mp h))

theorem digitTrans (hx : Mod60.narrow X) (hy : Mod60.narrow Y) (hz : Mod60.narrow Z)
    (h : direct X Y) (k : direct Y Z) : direct X Z := by
  have hζ := Complex.isPrimitiveRoot_exp 60 (by decide)
  exact (matching hζ hx hz).mpr
    (relatedTrans (cleanRaw hζ hx) ((matching hζ hx hy).mp h) ((matching hζ hy hz).mp k))

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action
