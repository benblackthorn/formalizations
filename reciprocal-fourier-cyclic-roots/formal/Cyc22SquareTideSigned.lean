module

public import Cyc22SquareTideLeft

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Literal rank criterion after bed_rank has straightened both colour
bits; the only sign change in the long/short chart is on Y by N. -/
theorem physical_ten {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l : Bool} {X Y M N : Finset Key}
    (lo : presents U l X Y) (hi : presents V false M N)
    (size : U.card=10) :
    (block q U V).rank<10 ↔ Harbor.dependent q X Y M N := by
  constructor
  · intro h
    obtain ⟨w,nz,k⟩ := left_ten size h
    refine ⟨recoverLong U w l,recoverShort U w l false,original_nz lo false nz,?_,?_⟩
    · intro t ht
      have e := observed hq lo false false k ((hi.zero t).mpr ht)
      simpa [factorBit] using e
    · intro t ht
      have e := observed hq lo false true k ((hi.one t).mpr ht)
      simpa [factorBit,sub_eq_add_neg] using e
  · rintro ⟨x,y,n,a⟩
    obtain ⟨z,h,b⟩ := Harbor.at_original lo n
    exact drop_ten size h b (Harbor.columns_zero hq lo hi a)

theorem common_fold {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {X Y M N : Finset Key} (c : X.card+Y.card=10) :
    (block q (bed false X Y) (bed false M N)).rank<10 ↔
      Basin.folded q Xᶜ (M∪N)ᶜ Y N (M∩N) := by
  rw [physical_ten hq (bed_read false _ _) (bed_read false _ _)
    (by rw [bed_size,c]),← Basin.fold_iff hq]
  simp only [Harbor.kernel,Harbor.dependent,Harbor.opposed,Harbor.signs,
    Harbor.same_packet]

end Tide
end Regular
end Grading
end Cyc22.Rect
