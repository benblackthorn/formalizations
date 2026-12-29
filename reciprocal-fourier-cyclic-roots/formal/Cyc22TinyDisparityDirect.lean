module

public import Cyc22TinyDisparity
public import Cyc22TinyPlaceRoot

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- No choice of a place or lift is required of the original support witness. -/
theorem disparity_direct
    (hq : IsPrimitiveRoot q 22) (nx : x ≠ 0) (law : Law (primal q) x)
    (size : V.card < 11) (one : ExactSupport x V) (two : ExactSupport (wave q x) (Aᶜ)) :
    let u := (paired V).card
    let v := (paired (Aᶜ)).card
    u + (11 - V.card) < v ∨ v + (11 - V.card) < u := by
  obtain ⟨P⟩ := Cyc22Tiny11.binary_place
  exact disparity (A := A) P hq nx law size one two

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
end
