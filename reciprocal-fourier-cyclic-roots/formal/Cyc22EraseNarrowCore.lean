module

public import Cyc22EraseNarrowTrace

public section

/- Only addition, subtraction and multiplication in the certificate.
   There is no division at the modulus. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
open scoped BigOperators Classical

/-- Odd positions used for the narrow reconstruction. -/
@[expose] def odd : Finset G := Finset.univ.filter (fun j : G => j.val % 2 = 1)
/-- Grid with the opposite pair one and twelve removed. -/
@[expose] def rest : Finset G := (Finset.univ.erase (1 : G)).erase 12

theorem odd_sides : (1 : G) ∈ odd ∧ (11 : G) ∈ odd := by decide

/-- Matrix and two vectors for the narrow support tests. -/
structure Data (R : Type) where
  /-- Matrix acting on the two narrow inputs. -/
  m : G → G → R
  /-- First grid function for the narrow test. -/
  x : G → R
  /-- Second grid function for the narrow test. -/
  y : G → R

namespace Data
variable {R : Type} [CommRing R] (s : Data R) (i : Index)

/-- Matrix transform of the first narrow vector. -/
@[expose] def X (k : G) : R := ∑ j : G, s.m k j * s.x j
/-- Matrix transform of the second narrow vector. -/
@[expose] def Y (k : G) : R := ∑ j : G, s.m k j * s.y j

/-- Product of first narrow inputs on A and their transforms off V. -/
@[expose] def D : R := (∏ k ∈ A i, s.x k) * ∏ j ∈ (V i)ᶜ, s.X j
/-- Product of second narrow inputs on V and their transforms off A. -/
@[expose] def P : R := (∏ j ∈ V i, s.y j) * ∏ k ∈ (A i)ᶜ, s.Y k

/-- First narrow product with one input factor omitted. -/
@[expose] def u (k : G) : R := (∏ t ∈ (A i).erase k, s.x t) * ∏ j ∈ (V i)ᶜ, s.X j
/-- First narrow product with one transform factor omitted. -/
@[expose] def v (j : G) : R := (∏ k ∈ A i, s.x k) * ∏ t ∈ ((V i)ᶜ).erase j, s.X t
/-- Second narrow product with one input factor omitted. -/
@[expose] def r (j : G) : R := (∏ t ∈ (V i).erase j, s.y t) * ∏ k ∈ (A i)ᶜ, s.Y k
/-- Second narrow product with one transform factor omitted. -/
@[expose] def f (k : G) : R := (∏ j ∈ V i, s.y j) * ∏ t ∈ ((A i)ᶜ).erase k, s.Y t

/-- Doubled first transform cofactor set to zero on the narrow column support. -/
@[expose] def other (j : G) : R := if j ∈ V i then 0 else 2 * s.v i j

/-- Unassigned odd value from the difference of the cofactors at zero and eleven. -/
@[expose] def free : R := s.u i 0 - s.u i 11 - ∑ j ∈ odd, s.other i j

/-- Odd values with the free contribution inserted at eleven. -/
@[expose] def b (j : G) : R := s.other i j + if j = 11 then s.free i else 0

/-- Odd transform of the completed narrow values. -/
@[expose] def delta (k : G) : R := ∑ j ∈ odd, s.m k j * s.b i j

/-- Extension from the narrow row support by opposite positions and the odd transform. -/
@[expose] def T (k : G) : R := if k ∈ A i then s.u i k else s.u i (buddy k) + s.delta i k

/-- Matrix entry in column one at the negative first hole. -/
@[expose] def E : R := s.m (-(hole i)) 1

/-- Scaled first-hole cofactor minus the contribution from all known columns. -/
@[expose] def N : R := 22 * s.v i (hole i) - ∑ k ∈ rest, s.m (-(hole i)) k * s.T i k

/-- Combination of the missing opposite pair with the scaled known narrow entries. -/
@[expose] def Z (k : G) : R :=
  if k = 1 then s.N i + s.E i * s.delta i 1
  else if k = 12 then s.N i - s.E i * s.delta i 1
  else 2 * s.E i * s.T i k

/-- Final narrow identity test against the second vector cofactors. -/
@[expose] def test : R :=
  (∑ j ∈ V i, s.r i j * (∑ k : G, s.m (-j) k * s.Z i k)) -
    22 * ∑ k ∈ (A i)ᶜ, s.f i k * s.Z i k

end Data

/-- Complex Fourier data for the narrow configuration. -/
@[expose] def complex (i : Index) (q : ℂ) : Data ℂ := ⟨coeff q,h i q,w i q⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
end
