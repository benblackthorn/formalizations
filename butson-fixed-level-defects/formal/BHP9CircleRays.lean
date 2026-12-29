module

public import BHP9GridSample
public import BHP9CircleOrbit
public import BHT1LiteralGroup

import BHP9GridTransport
import BHP9CircleVelocity
import BHT1CompactGroups

public section

/- Only two spectral frames and one finite sampled right inverse. The words
   live in the generated joint group of the actual H, not a free parameter. -/
noncomputable section
namespace BHP9.Packing
open Butson.SheetMeasure.Physical (Balanced)
open Butson.TensorScale.Literal

/-- Choose between the identity twist and the fifth-power twist modulo twelve. -/
@[expose] def station (b : Bool) : (ZMod 12)ˣ :=
  if b then ⟨5,5,by decide,by decide⟩ else 1

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ζ : ℂ}
    (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12) (ht : ∀ i j, H i j ^ 12 = 1)
    (hb : Balanced H)

/-- Product of lifted twist generators in the given list order. -/
@[expose] def word (us : List (ZMod 12)ˣ) : joint H hz ht hb :=
  us.foldr (fun u g => liftLetter H hz ht hb u * g) 1

/-- Conjugate a fourth power minus its inverse by the word for a selected tangent direction. -/
@[expose] def rays (w : Fin 15 → List (ZMod 12)ˣ) (b : Fin 15 → Bool)
    (k : Fin 15) : Matrix (I × I) (I × I) ℂ :=
  let A := action H hz ht hb
  let x := word H hz ht hb (w k)
  let g := (liftLetter H hz ht hb (station (b k)))^4
  A x * (A g - A (g⁻¹)) * A (x⁻¹)

theorem rays_live (spectra : ∀ j : Bool, Orbit (action H hz ht hb)
      ((liftLetter H hz ht hb (station j))^4))
    (w : Fin 15 → List (ZMod 12)ˣ) (b : Fin 15 → Bool) (k : Fin 15) :
    Velocity (action H hz ht hb) (rays H hz ht hb w b k) := by
  let : CompactSpace (joint H hz ht hb) := joint_compact H hz ht hb
  exact transported (action H hz ht hb) (word H hz ht hb (w k))
    ((spectra (b k)).velocity (action_continuous H hz ht hb)
      (action_faithful H hz ht hb))

theorem joint_of_orbits (six : Fintype.card I = 6)
    (spectra : ∀ j : Bool, Orbit (action H hz ht hb)
      ((liftLetter H hz ht hb (station j))^4))
    (w : Fin 15 → List (ZMod 12)ˣ) (b : Fin 15 → Bool)
    (p : Fin 15 → (I × I) × (I × I)) (im : Fin 15 → Bool)
    (Q : Matrix (Fin 15) (Fin 15) ℝ)
    (right : sample (rays H hz ht hb w b) p im * Q = 1) :
    Clock.Upper (Clock.jointDim H) :=
  joint_of_paths six hz ht hb (rays H hz ht hb w b)
    (rays_live H hz ht hb spectra w b) p im Q right

end BHP9.Packing
end
