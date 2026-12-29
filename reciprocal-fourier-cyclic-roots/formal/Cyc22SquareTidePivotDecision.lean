module

public import Cyc22SquareTidePivotLift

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

namespace Recovery
open Cyc22.Eleven
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {K : Type} [Field K] [DecidableEq K]

theorem blank_dead (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    blank n A=true ↔ dead A := by
  induction n with
  | zero =>
    constructor
    · intro no
      cases no
    · rintro ⟨w,nz,_⟩
      exact (nz (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
    have s := hunt_spec (n+1) (fun i => A i 0)
    rw [blank]
    cases k : hunt (n+1) (fun i => A i 0) with
    | none =>
      rw [k] at s
      exact ⟨fun _ => leading_blank A s,fun _ => rfl⟩
    | some j =>
      rw [k] at s
      have p : rotate A j 0 0≠0 := by
        change A (flipIndex j 0) 0≠0
        rw [show flipIndex j 0=j by simp [flipIndex]]
        exact s
      change blank n (shrink (rotate A j))=true ↔ _
      rw [ih,← rotate_dead A j]
      exact ⟨shrink_in _ p,shrink_out _ p⟩

theorem blank_det (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    blank n A=true ↔ A.det=0 :=
  (blank_dead n A).trans (dead_iff A)

end Recovery
end Tide
end Regular
end Grading
end Cyc22.Rect
