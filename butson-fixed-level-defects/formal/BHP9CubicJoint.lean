module

public import BHP9CubicTrace
public import BHP9CircleRays

public section

/- S and M are finite matrix tests on the same ordered H. No test table
   or existence of a particular H is asserted by this implication. -/
noncomputable section
namespace BHP9.Packing
open Butson.SheetMeasure.Physical (Balanced)
open Butson.TensorScale.Literal

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ζ : ℂ}
    (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12) (ht : ∀ i j, H i j ^ 12 = 1)
    (hb : Balanced H)

/-- Fourth power of the action of the original or fifth-power generator. -/
@[expose] def fourth (j : Bool) : Matrix (I × I) (I × I) ℂ :=
  action H hz ht hb ((liftLetter H hz ht hb (station j))^4)

theorem two_spectra (six : Fintype.card I = 6) (t : Bool → ℝ)
    (S : ∀ j, Spectral (fourth H hz ht hb j) (t j)) (j : Bool) :
    ∃ s : Orbit (action H hz ht hb) ((liftLetter H hz ht hb (station j))^4), Sizes s := by
  have card : Fintype.card (I × I) = 36 := by
    rw [Fintype.card_prod,six]
  exact spectrum card
    (Unitary.star_mul_self_of_mem
      (action_unitary H hz ht hb ((liftLetter H hz ht hb (station j))^4))) (S j)

theorem joint_of_SM (six : Fintype.card I = 6) (t : Bool → ℝ)
    (S : ∀ j, Spectral (fourth H hz ht hb j) (t j))
    (w : Fin 15 → List (ZMod 12)ˣ) (b : Fin 15 → Bool)
    (p : Fin 15 → (I × I) × (I × I)) (im : Fin 15 → Bool)
    (Q : Matrix (Fin 15) (Fin 15) ℝ)
    (M : sample (rays H hz ht hb w b) p im * Q = 1) :
    Clock.Upper (Clock.jointDim H) :=
  joint_of_orbits H hz ht hb six
    (fun j => Classical.choose (two_spectra H hz ht hb six t S j)) w b p im Q M

end BHP9.Packing
end
