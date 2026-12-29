module

public import Cyc22SquareTideHighCut
public import Mathlib.Data.Finset.Powerset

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

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The bit mask of Y is least among the masks of its dilates. -/
@[expose] def headFirst (Y : Finset Key) : Prop :=
  ∀ i : Dial,digitCode Y≤digitCode (travel (dialAt i) Y)

theorem lead_head {P : Tile} (h : Lead P) : headFirst P.1 := by
  intro i
  have e := h i
  change 2048*digitCode P.1+digitCode P.2 ≤
    2048*digitCode (travel (dialAt i) P.1) + digitCode (travel (dialAt i) P.2) at e
  have a : digitCode (travel (dialAt i) P.2)<2048 :=
    pack_bound (travel (dialAt i) P.2) 11
  by_contra out
  have hlt := lt_of_not_ge out
  have lower : 2048 * digitCode (travel (dialAt i) P.1) + 2048 ≤
      2048 * digitCode P.1 := by
    simpa only [Nat.mul_succ] using
      (Nat.mul_le_mul_left 2048 (Nat.succ_le_of_lt hlt))
  have upper : 2048 * digitCode P.1 <
      2048 * digitCode (travel (dialAt i) P.1) + 2048 :=
    lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) e) (Nat.add_lt_add_left a _)
  exact (not_lt_of_ge lower) upper

/-- The set of keys whose bits are set in the natural number a. -/
@[expose] def decode (a : ℕ) : Finset Key :=
  Finset.univ.filter fun t => a / 2^t.val % 2 = 1

/-- These candidates are *tested* for lead coverage below. -/
@[expose] def letters : ℕ → Finset (Finset Key)
  | 2 => {decode 96}
  | 3 => {decode 52,decode 97}
  | 4 => {decode 46,decode 53,decode 240,decode 360}
  | 5 => {decode 47,decode 220,decode 234,decode 241,decode 361,decode 570}
  | _ => ∅

/-- All k-element subsets of the key set. -/
@[expose] def bunch (k : ℕ) := Finset.powersetCard k (Finset.univ : Finset Key)

theorem in_bunch {k : ℕ} {Y : Finset Key} (h : Y.card=k) : Y∈bunch k :=
  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩

/-- The list for size r contains every centered first set with least mask under dilation. -/
@[expose] def Heads (r : ℕ) : Prop :=
  ∀ Y∈bunch r,center Y=0 → headFirst Y → Y∈letters r

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
