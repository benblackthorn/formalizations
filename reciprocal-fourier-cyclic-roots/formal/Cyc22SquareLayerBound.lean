module

public import Cyc22SquareSubsetSix
public import Cyc22NonfitMinor
public import Cyc22RectOriginal
import Cyc22RectFirstRead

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

/-- If both row layers fit inside the sizes of their corresponding
column layers, no original capacity or strict-direction tag can fire. -/
theorem matched_rank {q : ℂ} (hq : IsPrimitiveRoot q 22) (U V : Shore)
    (x : high U≤high V) (y : low U≤low V) :
    (block q U V).rank=U.card := by
  have u := (figures U).1
  have v := (figures V).1
  have a := Over.overlap_bound U
  have b := Over.overlap_bound V
  refine untagged_rank hq U V (by omega) (by omega) (by omega) ?_
  rw [fires_cases]
  rintro (⟨d,_⟩|⟨d,_⟩)
  · exact (not_lt_of_ge x) d
  · exact (not_lt_of_ge y) d

theorem matched_submatrix {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l : Bool} {X Y : Finset Key}
    (lo : presents U l X Y) (long : high V≤X.card) (short : Y.card≤low V) :
    high V + Y.card ≤ (block q U V).rank := by
  obtain ⟨R,a⟩ := Finset.powersetCard_nonempty.mpr long
  obtain ⟨sub,c⟩ := Finset.mem_powersetCard.mp a
  have e := Over.smaller_rows (V:=V) q (Over.shrink lo sub)
  obtain ⟨one,two,_⟩ := Over.read_form l R Y
  have b := (figures V).2.1
  have x : high (Over.form l R Y)≤high V := by omega
  have y : low (Over.form l R Y)≤low V := by omega
  rw [matched_rank hq _ _ x y,Over.card_form,c] at e
  exact e

end Singleton

end Regular

end Grading

end Cyc22.Rect
