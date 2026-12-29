module

public import Cyc22SquareKeelCensus00
public import Cyc22SquareKeelCensus01
public import Cyc22SquareKeelCensus02
public import Cyc22SquareKeelCensus03
public import Cyc22SquareKeelCensus04
public import Cyc22SquareKeelCensus05
public import Cyc22SquareKeelCensus06
public import Cyc22SquareKeelCensus07
public import Cyc22SquareKeelCensus08
public import Cyc22SquareKeelCensus09
public import Cyc22SquareKeelCensus10
public import Cyc22SquareKeelCensus11
public import Cyc22SquareKeelCensus12
public import Cyc22SquareKeelCensus13
public import Cyc22SquareKeelCensus14
public import Cyc22SquareKeelCensus15
public import Cyc22SquareKeelCensus16
public import Cyc22SquareKeelCensus17
public import Cyc22SquareKeelCensus18
public import Cyc22SquareKeelCensus19
public import Cyc22SquareKeelCensus20
public import Cyc22SquareKeelCensus21
public import Cyc22SquareKeelCensus22
public import Cyc22SquareKeelCensus23
public import Cyc22SquareKeelCensus24
public import Cyc22SquareKeelCensus25
public import Cyc22SquareKeelCensus26
public import Cyc22SquareKeelCensus27
public import Cyc22SquareKeelCensus28
public import Cyc22SquareKeelCensus29
public import Cyc22SquareKeelCensus30
public import Cyc22SquareKeelCensus31
public import Cyc22SquareKeelCensus32
public import Cyc22SquareKeelCensus33
public import Cyc22SquareKeelCensus34
public import Cyc22SquareKeelCensus35
public import Cyc22SquareKeelCensus36
public import Cyc22SquareKeelCensus37
public import Cyc22SquareKeelCensus38
public import Cyc22SquareKeelCensus39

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

open Cyc22.Eleven.Fixture.Transport hiding Code

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem rejected (u : Fin 40) : Rejects u := by
  have all40 : ∀ j : Fin 40, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨
    j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨
    j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨
    j=37 ∨ j=38 ∨ j=39 := by decide
  rcases all40 u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact discard_0
  · exact discard_1
  · exact discard_2
  · exact discard_3
  · exact discard_4
  · exact discard_5
  · exact discard_6
  · exact discard_7
  · exact discard_8
  · exact discard_9
  · exact discard_10
  · exact discard_11
  · exact discard_12
  · exact discard_13
  · exact discard_14
  · exact discard_15
  · exact discard_16
  · exact discard_17
  · exact discard_18
  · exact discard_19
  · exact discard_20
  · exact discard_21
  · exact discard_22
  · exact discard_23
  · exact discard_24
  · exact discard_25
  · exact discard_26
  · exact discard_27
  · exact discard_28
  · exact discard_29
  · exact discard_30
  · exact discard_31
  · exact discard_32
  · exact discard_33
  · exact discard_34
  · exact discard_35
  · exact discard_36
  · exact discard_37
  · exact discard_38
  · exact discard_39

theorem nominated {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {x : HalfFrame} {b : Bool} {g : Code} {a : Head} {Z : FourSet}
    (d : sortedData a Z) (hp : issue x b g a Z ∈ tier q 7 6) : listed a Z := by
  obtain ⟨f,g₀⟩ := issue_necessary hq d hp
  obtain ⟨i,r⟩ := reduced_header d.1 f
  rw [←r] at g₀ ⊢
  exact after_windows (rejected i) d.2 g₀

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
