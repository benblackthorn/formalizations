module

public import Cyc22SquareKeelMidpoint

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

/-- One representative of each inverse pair in F₁₁* ∖ {1}.
The fixed point 10 is covered; it is not charged as a free dyad. -/
@[expose] def ratioWord (i : Fin 5) : Key :=
  match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | _ => 10

/-- Normalized triple containing zero, one and a listed ratio. -/
@[expose] def prongs (i : Fin 5) : Finset Key := {0,1,ratioWord i}

theorem ratio_distinct : ∀ i,ratioWord i≠0 ∧ ratioWord i≠1 := by decide +kernel

theorem ratio_list : ∀ r : Key,r≠0 → r≠1 →
    ∃ i,ratioWord i=r ∨ r*ratioWord i=1 := by decide +kernel

theorem ratio_no_inverse : ∀ i j, ratioWord i≠10 →
    ratioWord i*ratioWord j≠1 := by decide +kernel

theorem cross_pair {a b : Key} (an : a≠0) (bn : b≠0) (ne : a≠b) :
    ∃ (i : Fin 5) (s : Fin 10),
      (fullSpan s=a ∧ fullSpan s*ratioWord i=b) ∨
      (fullSpan s=b ∧ fullSpan s*ratioWord i=a) := by
  let r := a⁻¹*b
  have e : a*r=b := by
    change a*(a⁻¹*b)=b
    rw [←mul_assoc,mul_inv_cancel₀ an,one_mul]
  have nz : r≠0 := by
    intro z; rw [z,mul_zero] at e; exact bn e.symm
  have diff : r≠1 := by
    intro z; rw [z,mul_one] at e; exact ne e
  obtain ⟨i,h|h⟩ := ratio_list r nz diff
  · obtain ⟨s,d⟩ := full_cover a an
    exact ⟨i,s,.inl ⟨d,by rw [d,h,e]⟩⟩
  · obtain ⟨s,d⟩ := full_cover b bn
    exact ⟨i,s,.inr ⟨d,by rw [d,←e,mul_assoc,h,mul_one]⟩⟩

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
