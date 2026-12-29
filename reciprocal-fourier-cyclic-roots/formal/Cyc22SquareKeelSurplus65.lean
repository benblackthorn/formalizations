module

public import Cyc22SquareKeelLine65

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

/-- Codes in the ordered complement of ±1. -/
@[expose] def climb (n : ℕ) : Key := if n=0 then 0 else ↑(n+1)

/-- Index in increasing order the natural numbers other than s. -/
@[expose] def skipAt (s n : ℕ) : ℕ := if n<s then n else n+1

/-- Send the two entries of the indexed prefix to keys by the map climb. -/
@[expose] def extraPair (i : Fin 36) : Key × Key :=
  (climb (prefixKeys i).1.val,climb (prefixKeys i).2.val)

/-- Index the seven remaining positions after omitting the two prefix positions. -/
@[expose] def spare (i : Fin 36) (k : Fin 7) : Key :=
  climb (skipAt (prefixKeys i).1.val (skipAt ((prefixKeys i).2.val-1) k.val))

theorem extraPair_covers : ∀ x y : Key,x.val<y.val →
    ({1,10,x,y}:Finset Key).card=4 → ∃ i,extraPair i=(x,y) := by decide +kernel

theorem spare_covers : ∀ i : Fin 36,∀ x : Key,
    x∉({1,10,(extraPair i).1,(extraPair i).2}:Finset Key) →
    ∃ k,spare i k=x := by
  intro i
  rcases slots36 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem spare_order : ∀ i : Fin 36,∀ a b : Fin 7,
    (spare i a).val<(spare i b).val → a.val<b.val := by
  intro i
  rcases slots36 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
