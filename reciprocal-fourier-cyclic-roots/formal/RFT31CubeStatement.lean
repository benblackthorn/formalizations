module

public import RFT31PeelStatement
public import RFT31ShortStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

/-- Occurrences, not distinct colors. The index type can change under products. -/
structure Packet (s : ℕ) where
  /-- Type indexing the terms of the phase packet. -/
  Label : Type
  /-- Finite set of labels contributing to the packet. -/
  support : Finset Label
  /-- Integer coefficient of each packet term. -/
  coeff : Label → ℤ
  /-- Complex phase assigned to each label. -/
  phase : Label → ℂ
  roots : ∀ j ∈ support, phase j ^ (3 ^ (s+1)) = 1

variable {s : ℕ}

/-- Weighted sum of the supported phases. -/
noncomputable abbrev value (e : Packet s) : ℂ :=
  weighted e.support e.coeff e.phase

/-- Cubes of the phases occurring on the support. -/
noncomputable abbrev classes (e : Packet s) : Finset ℂ :=
  e.support.image (fun i => e.phase i ^ 3)

/-- Weighted sum of supported phases having the specified cube. -/
noncomputable abbrev sector (e : Packet s) (c : ℂ) : ℂ :=
  weighted (piece e.support e.phase 3 c) e.coeff e.phase

/-- Sum of squared moduli of the phase-class sums. -/
noncomputable abbrev fee (e : Packet s) : ℂ :=
  ∑ c ∈ classes e, mass (sector e c)

/-- A root of the prescribed power-of-three order up to sign. -/
@[expose] def signedColor (s : ℕ) (x : ℂ) : Prop :=
  ∃ z : ℂ, z ^ (3 ^ (s+1)) = 1 ∧ (x = z ∨ x = -z)

/-- Integer right side retained as one occurrence in the unit cube class. -/
@[expose] def normProjection : Prop :=
  ∀ (h : ℕ) (e f : Packet h) (n : ℤ),
    mass (value e) + mass (value f) = (n : ℂ) → fee e + fee f = (n : ℂ)

/-- Applies to arbitrary elements of the order, including exact quotients. -/
@[expose] def twoMass : Prop :=
  ∀ (h : ℕ) (ρ x y : ℂ), IsPrimitiveRoot ρ (3 ^ (h+1)) →
    x ∈ palette ρ → y ∈ palette ρ →
    mass x + mass y = 2 → mass x = 1 ∧ mass y = 1 ∧ signedColor h x ∧ signedColor h y

/-- For total one no two independent nonzero contributions can occur. -/
@[expose] def oneMass : Prop :=
  ∀ (h : ℕ) (ρ x y : ℂ), IsPrimitiveRoot ρ (3 ^ (h+1)) →
    x ∈ palette ρ → y ∈ palette ρ → mass x + mass y = 1 → x = 0 ∨ y = 0

/-- Two ordinary and two alternating entries of the same order. The
only relation needed between the two pairs is coordinatewise parity. -/
@[expose] def signedDescent : Prop :=
  ∀ (s a : ℕ) (ρ x y p q : ℂ), IsPrimitiveRoot ρ (3 ^ (s+1)) →
    x ∈ palette ρ → y ∈ palette ρ → p ∈ palette ρ → q ∈ palette ρ →
    mass x + mass y = 2 → mass p + mass q = 2 * 3 ^ a →
    cut ρ 2 (p-x) → cut ρ 2 (q-y) →
      signedColor s x ∧ signedColor s y ∧ mass x = 1 ∧ mass y = 1 ∧
      mass p = 3 ^ a ∧ mass q = 3 ^ a ∧
      (p = lambda ρ s ^ a * x ∨ p = -(lambda ρ s ^ a * x)) ∧
      (q = lambda ρ s ^ a * y ∨ q = -(lambda ρ s ^ a * y))

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
