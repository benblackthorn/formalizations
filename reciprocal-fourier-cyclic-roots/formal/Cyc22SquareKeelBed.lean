module

public import Cyc22SquareKeelAffirm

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

/-- Support built by placing two sets in opposite parity layers. -/
@[expose] def bed := @Cyc22.Rect.Grading.Over.form

theorem bed_read (b : Bool) (X Y : Finset Key) :
    presents (bed b X Y) b X Y := by
  have h₁ : ∀ t, label b t∈bed b X Y ↔ t∈X := by
    intro t
    cases b <;> simp [bed,Over.form,Finset.mem_image,same_label]
  have h₂ : ∀ t, label (!b) t∈bed b X Y ↔ t∈Y := by
    intro t
    cases b <;> simp [bed,Over.form,Finset.mem_image,same_label]
  intro d t
  cases d
  · cases b <;> exact h₁ t
  · cases b <;> exact h₂ t

theorem read_bed {L : Shore} {b : Bool} {X Y : Finset Key}
    (p : presents L b X Y) : bed b X Y=L := by
  ext i
  obtain ⟨d,x,rfl⟩ := address_cases i
  have h := bed_read b X Y
  by_cases eq : d=b
  · subst d
    rw [h.zero,p.zero]
  · have e : d=(!b) := by cases d <;> cases b <;> simp_all
    rw [e,h.one,p.one]

theorem bed_size (b : Bool) (X Y : Finset Key) :
    (bed b X Y).card=X.card+Y.card := by
  have k := ((bed_read b X Y).split (fun _ => 0)).1
  omega

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
