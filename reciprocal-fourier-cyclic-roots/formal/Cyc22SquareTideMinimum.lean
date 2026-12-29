module

public import Cyc22SquareTideCircular
public import Mathlib.Data.Finset.Max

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

/-- The grade of P is least in its orbit under dilation. -/
@[expose] def Lead (P : Tile) : Prop := ∀ i : Dial, grade P≤grade (wind i P)

instance (P : Tile) : Decidable (Lead P) := by
  unfold Lead
  infer_instance

theorem lead_le {P Q : Tile} (p : Lead P) (k : Q∈wheelSet P) : grade P≤grade Q := by
  obtain ⟨i,rfl⟩ := wheel_read.mp k
  exact p i

theorem first_exists (P : Tile) : ∃ Q : Tile,Lead Q ∧ P∈wheelSet Q := by
  obtain ⟨Q,m,e⟩ := Finset.exists_max_image (wheelSet P)
    (fun T => -(grade T:ℤ)) ⟨P,wheel_self P⟩
  refine ⟨Q,?_,wheel_reverse m⟩
  intro i
  have k : wind i Q∈wheelSet Q := wheel_read.mpr ⟨i,rfl⟩
  have a : -(grade (wind i Q):ℤ) ≤ -(grade Q:ℤ) := e _ (wheel_chain k m)
  exact Int.ofNat_le.mp (Int.neg_le_neg_iff.mp a)

theorem unique_lead {P Q T : Tile} (p : Lead P) (q : Lead Q)
    (x : T∈wheelSet P) (y : T∈wheelSet Q) : P=Q :=
  grade_unique (Nat.le_antisymm
    (lead_le p (wheel_chain (wheel_reverse y) x))
    (lead_le q (wheel_chain (wheel_reverse x) y)))

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
