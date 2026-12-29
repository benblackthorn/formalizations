module

import BHP3RowsFixed
import BHP3GaussComplex
public import BHP3BucketOrbit

public section

/- One physical complex equation on rational entries suffices for
all four powers. Conversely the nonzero powers include 1. -/
namespace BHP3Rect.Stack
open Rows Paired Full Square

variable {I : Type} [Fintype I] (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)
  (A : I → I → F)

theorem orbit_valid (x : I × I → ℚ) (u : F) :
    Valid (phase ζ hζ) A u (fun p => Rat.castHom ℂ (x p)) ↔
    ∀ i k, orbitRow (fun j => A i j - A k j) (fun j => x (i,j) - x (k,j)) u = 0 := by
  obtain ⟨η,hi,he⟩ := Integral.chosen_embedding ζ hζ
  rw [valid_row]
  refine forall_congr' fun i => forall_congr' fun k => ?_
  rw [← hi.eq_iff,read_orbit ζ hζ η he,map_zero]
  simp only [signal,checkRow,map_sub]

theorem via_rational (x : I × I → ℚ) :
    Valid (phase ζ hζ) A 1 (fun p => Rat.castHom ℂ (x p)) ↔
      Satisfies digit A x := by
  have hn : (phase ζ hζ).val 1 ≠ 1 := (Spectrum.Listed.guards hζ).1
  rw [satisfies_map (Rat.castHom ℂ) digit A x,← tested hn]
  constructor
  · intro h u hu
    rw [orbit_valid] at h ⊢
    exact fun i k => orbit_zero _ _ (h i k) hu
  · exact fun h => h 1 (by decide)

theorem rational_dimension [DecidableEq I]
    (h : ∀ u : F, u ≠ 0 → Balance (phase ζ hζ) A u) :
    Module.finrank ℚ (tangent (Rat.castHom ℂ) (phase ζ hζ) A) =
      Module.finrank ℂ (stillAll (action (phase ζ hζ) A)) := by
  have hn : (phase ζ hζ).val 1 ≠ 1 := (Spectrum.Listed.guards hζ).1
  refine descend (Rat.castHom ℂ) (phase ζ hζ) A digit
    (stillAll (action (phase ζ hζ) A)) (via_rational ζ hζ A) ?_
  intro y
  rw [stillAll_iff,← tested hn]
  exact forall_congr' fun u => forall_congr' fun hu => (valid_iff (h u hu) y).symm

end BHP3Rect.Stack
