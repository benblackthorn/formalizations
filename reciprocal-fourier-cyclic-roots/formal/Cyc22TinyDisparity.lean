module

import Cyc22Shared93Phase
public import Cyc22TinyLabels

public section

open Cyc22.Shared93 renaming cyclic → period

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Only an independent characteristic-two test field is supplied. No reduction
    from ℂ, choice of a nonzero reduced minor or key-count premise is supplied. -/
theorem disparity {K : Type} [Field K] (P : Cyc22Tiny11.Place K)
    (hq : IsPrimitiveRoot q 22) (nx : x ≠ 0) (law : Law (primal q) x)
    (size : V.card < 11) (one : ExactSupport x V) (two : ExactSupport (wave q x) (Aᶜ)) :
    let u := (paired V).card
    let v := (paired (Aᶜ)).card
    u + (11 - V.card) < v ∨ v + (11 - V.card) < u := by
  change (paired V).card + (11 - V.card) < (paired (Aᶜ)).card ∨
    (paired (Aᶜ)).card + (11 - V.card) < (paired V).card
  by_contra held
  obtain ⟨lower,upper⟩ := picks_of_input (A := A) hq nx law size one two held
  obtain ⟨off,rows⟩ := signed_rows (A := A) hq one two
  have inj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h
    change (a : ℂ) = (b : ℂ) at h
    exact Int.cast_injective h
  exact vector_ne nx (Cyc22Tiny11.Orbit.inject P (Int.castRingHom ℂ) inj (Int.castRingHom K)
    (q^12) (period hq) (nontrivial_key hq) (marked V) (marked A) lower upper
    (vector x) off rows)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Tiny
end
