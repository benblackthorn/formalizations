module

public import Cyc22SquareKeelRegister3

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

/-- The number of entries in the table for the given row and column modes. -/
@[expose] def batch : Bool → Bool → ℕ
  | false,false => 38
  | true,false => 42
  | false,true => 8
  | true,true => 8

/-- The configuration and five slots at the given index in the table for modes b and d. -/
@[expose] def ticket : (b d : Bool) → Fin (batch b d) → Token
  | false,false => wood
  | true,false => steel
  | false,true => reedAP
  | true,true => reedSkew

/-- The five chosen keys followed by the two key sets of the configuration. -/
@[expose] def frameData (t : Token) := (t.2.keys,t.1.M,t.1.N)

/-- The appropriate table contains the pair of configuration p and five slots Z. -/
@[expose] def occurs (p : Rig) (Z : FiveSlots) (b : Bool) : Prop :=
  ∃ i : Fin (batch b p.full),ticket b p.full i=(p,Z)

instance (p : Rig) (Z : FiveSlots) (b : Bool) : Decidable (occurs p Z b) := by
  unfold occurs
  infer_instance

theorem sound_row (b d : Bool) :
    ∀ i, (ticket b d i).1.ok ∧ rising (ticket b d i).2 ∧ (ticket b d i).1.full=d := by
  cases b <;> cases d <;> decide +kernel

theorem span8 : ∀ i : Fin 8, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide +kernel
theorem span38 : ∀ i : Fin 38, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨
  i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨
  i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨
  i=37 := by decide +kernel
theorem span42 : ∀ i : Fin 42, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨
  i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨
  i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨
  i=39 ∨ i=40 ∨ i=41 := by decide +kernel

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
