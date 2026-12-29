module

public import Cyc22SquareParadeIdentity

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Parade

open Beacon

theorem read_lines {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {l f : Bool} {U V : Shore} {X M N : Finset Key} {a b : Key}
    (lo : presents U l X {a,b}) (hi : presents V f M N)
    {w : ↥U → ℂ} (null : (block q V U).mulVec w=0) (ne : a≠b) :
    lines q X M N a b (recoverLong U w l)
      (recoverShort U w l f a) (recoverShort U w l f b) := by
  have dyad (t : Key) : packet q {a,b} (recoverShort U w l f) t =
      shortWave q a b (recoverShort U w l f a) (recoverShort U w l f b) t := by
    rw [packet,Finset.sum_insert (by simp [ne]),Finset.sum_singleton,shortWave]
  constructor
  · intro t ht
    have p := observed hq lo f f null ((hi.zero t).mpr ht)
    rw [dyad,show factorBit true f*factorBit true f=1 by
      cases f <;> simp [factorBit],one_mul] at p
    exact eq_neg_of_add_eq_zero_left p
  · intro t ht
    have p := observed hq lo f (!f) null ((hi.one t).mpr ht)
    rw [dyad,show factorBit true f*factorBit true (!f)= -1 by
      cases f <;> simp [factorBit]] at p
    linear_combination p

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
