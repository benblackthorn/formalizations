module

public import Cyc22SquareTenFilters
public import Cyc22SquareTenHoleReject

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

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

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

/-- Assignment of the two quadratic character classes in either order. -/
@[expose] def Classes (M N : Finset Z) : Prop :=
  (M=pos11 ∧ N=neg11) ∨ (M=neg11 ∧ N=pos11)

variable {q : ℂ} {w : Frame.MapKey} {H Y M N : Finset Z}

theorem Apart.reject (p : Apart M N) (s : Sample q w H Y M N)
    (hq : IsPrimitiveRoot q 22) (size : H.card=3) (len : Y.card=2)
    (m : M.card=4) : False := by
  have x := s.flat hq p.cover (by omega) len
  exact four_guard M (Finset.mem_powersetCard.mpr ⟨p.in_units,m⟩)
    (p.small (x.moments hq size len))

theorem Apart.recover (p : Apart M N) (m : M.card=5) (h : Chain (signs M N)) :
    Classes M N := by
  have test := five_guard M (Finset.mem_powersetCard.mpr ⟨p.in_units,m⟩)
  have result := test (p.large h)
  rcases result with rfl|rfl
  · exact .inl ⟨rfl,p.complement.trans (by decide)⟩
  · exact .inr ⟨rfl,p.complement.trans (by decide)⟩

theorem Apart.two (p : Apart M N) (s : Sample q w H Y M N)
    (hq : IsPrimitiveRoot q 22) (size : H.card=3) (len : Y.card=2) (m : M.card=5) :
    Classes M N ∧ Flat q w (signs M N) H Y := by
  have h := s.flat hq p.cover (by omega) len
  exact ⟨p.recover m (from_three (h.moments hq size len)),h⟩

theorem Apart.three (p : Apart M N) (s : Sample q w H Y M N)
    (hq : IsPrimitiveRoot q 22) (size : H.card=4) (len : Y.card=3) (m : M.card=5) :
    Classes M N ∧ Line q w (signs M N) H Y := by
  have h := s.line hq p.cover (by omega) len
  exact ⟨p.recover m (h.moments hq size len),h⟩

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
