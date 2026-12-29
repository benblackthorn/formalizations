module

public import RFT31TernaryStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

/-- Integral rotations on a common field. Prime ideals are *not*
assumed to be fixed by these rotations. -/
@[expose] def motions (K : Subfield ℂ) (N : ℕ) : Prop :=
  (∀ z : ℂ, z^N = 1 → z ∈ integers K) ∧
    ∀ a : ℕ, a.Coprime N →
      ∃ f : ↥(integers K) →+* ↥(integers K), ∀ y, y^N = 1 → f y = y^a

variable {n : ℕ} [NeZero n]

/-- A single integral presentation of the actual ternary Fourier data. -/
structure Model (K : Subfield ℂ) (ω : ℂ) (B : ZMod n → ℂ) where
  /-- Integral element used as the Fourier parameter. -/
  z : integers K
  /-- Word with values in the ring of integers. -/
  vals : ZMod n → integers K
  hz : (z : ℂ) = ω
  hval : ∀ j, (vals j : ℂ) = B j

variable {K : Subfield ℂ}

/-- All places matter here, not one choice of Frobenius. -/
@[expose] def silent (q : ℕ) (v : integers K) : Prop :=
  ∀ P : Ideal (integers K), P.IsPrime → (q : integers K) ∈ P → v ∈ P

/-- A transform at one scalar; may also be used over a residue domain. -/
abbrev wave {R : Type*} [CommRing R] (z : R) (f : ZMod n → R) : R :=
  ∑ j : ZMod n, z^j.val * f j

/-- Product of the wave and the opposite wave for squared letters. -/
abbrev weight {R : Type*} [CommRing R] (z : R) (f : ZMod n → R) (k : ZMod n) : R :=
  wave (z^k.val) f * wave ((z^k.val)^(n-1)) (fun j => f j ^ 2)

variable {ω : ℂ} {B : ZMod n → ℂ}

/-- Frequency weight computed from the integral model. -/
noncomputable abbrev readW (D : Model K ω B) (k : ZMod n) := weight D.z D.vals k

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
