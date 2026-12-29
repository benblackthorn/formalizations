module

public import Cyc22SquareKeelOrderFive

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

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- On the ordered carrier after applying bed_rank. The high first
bit is now literally false. No transposition of counted labels. -/
theorem physical_nine {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l : Bool} {X Y M N : Finset Key}
    (lo : presents U l X Y) (hi : presents V false M N)
    (size : U.card=9) :
    (block q U V).rank<9 ↔ Harbor.dependent q X Y M N := by
  constructor
  · intro h
    obtain ⟨w,nz,k⟩ := left_nine size h
    refine ⟨recoverLong U w l,recoverShort U w l false,original_nz lo false nz,?_,?_⟩
    · intro t ht
      have e := observed hq lo false false k ((hi.zero t).mpr ht)
      simpa [factorBit] using e
    · intro t ht
      have e := observed hq lo false true k ((hi.one t).mpr ht)
      simpa [factorBit,sub_eq_add_neg] using e
  · rintro ⟨x,y,n,a⟩
    obtain ⟨z,h,b⟩ := Harbor.at_original lo n
    exact drop_nine size h b (Harbor.columns_zero hq lo hi a)

theorem short_bit {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {X Y M N : Finset Key} (x : X.card=6) (y : Y.card=3) :
    (block q (bed false X Y) (bed false M N)).rank<9 ↔
      Harbor.kernel (W q) X Y M N := by
  rw [physical_nine hq (bed_read false _ _) (bed_read false _ _)
    (by rw [bed_size,x,y])]
  simp only [Harbor.kernel,Harbor.dependent,Harbor.opposed,Harbor.signs,
    Harbor.same_packet]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
