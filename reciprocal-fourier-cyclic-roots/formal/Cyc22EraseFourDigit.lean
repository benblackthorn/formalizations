module

public import Cyc22EraseFourSubstitute

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Four coefficients of a jet through degree three. -/
structure Digit (R : Type*) where
  /-- Constant coefficient of the four-entry jet. -/
  k₀ : R
  /-- Linear coefficient of the four-entry jet. -/
  k₁ : R
  /-- Quadratic coefficient of the four-entry jet. -/
  k₂ : R
  /-- Cubic coefficient of the four-entry jet. -/
  k₃ : R

section
variable {R : Type*} [CommRing R]

/-- Coefficientwise sum of two jets. -/
@[expose] def join (x y : Digit R) : Digit R :=
  ⟨x.k₀ + y.k₀, x.k₁ + y.k₁, x.k₂ + y.k₂, x.k₃ + y.k₃⟩

/-- Truncated convolution of the four jet coefficients. -/
@[expose] def fuse (x y : Digit R) : Digit R :=
  ⟨x.k₀*y.k₀, x.k₀*y.k₁+x.k₁*y.k₀, x.k₀*y.k₂+x.k₁*y.k₁+x.k₂*y.k₀,
    x.k₀*y.k₃+x.k₁*y.k₂+x.k₂*y.k₁+x.k₃*y.k₀⟩

/-- Sum of paired jet products over the four triples of a slice. -/
@[expose] def fourWay (A D : Key → Key → Key → Digit R) (r s t u : Key) : Digit R :=
  join (join (join (fuse (A r s t) (D r s t)) (fuse (A r s u) (D r s u)))
    (fuse (A r t u) (D r t u))) (fuse (A s t u) (D s t u))

/-- Four jet coefficients from the seven weighted determinant packets. -/
@[expose] def limbs (S : ℕ → Ray R) : Digit R :=
  ⟨(30*450*4500) * packet (S 1) (S 2) (S 3),
   (30*450*33750) * packet (S 1) (S 2) (S 4),
   (30*450*202500) * packet (S 1) (S 2) (S 5) +
     (30*4500*33750) * packet (S 1) (S 3) (S 4),
   (30*450*1012500) * packet (S 1) (S 2) (S 6) +
     (30*4500*202500) * packet (S 1) (S 3) (S 5) +
     (450*4500*33750) * packet (S 2) (S 3) (S 4)⟩

end

/-- Rank-one data for the chosen three positions and three exponents. -/
@[expose] def plate {R : Type*} [CommRing R] (m n r : ℕ) (v j l c : Key) : ℕ → Ray R :=
  atoms (fun i => ((slot j l c i).val : R)) (fun k => (slot m n r k : R)) (v.val:R)

/-- Jet coefficients extracted from the prescribed position and exponent lists. -/
@[expose] def digits (R : Type*) [CommRing R] (m n r : ℕ) (v j l c : Key) : Digit R :=
  limbs (plate (R := R) m n r v j l c)

/-- Jet coefficients for three indices of an exponent map. -/
@[expose] def trays (R : Type*) [CommRing R] (e : Key → ℕ) (v j l c x y z : Key) :=
  digits R (e x) (e y) (e z) v j l c

/-- Sum of the four left and right jet products over a slice. -/
@[expose] def deckDigits (R : Type*) [CommRing R] (v j l a b d c r s t u : Key) :=
  fourWay (trays R left v j l c) (trays R right a b d c) r s t u

/-- Integer polynomial of degree at most three with the given jet coefficients. -/
@[expose] def poly (x : Digit ℤ) : P := C x.k₀ + C x.k₁*X + C x.k₂*X^2 + C x.k₃*X^3

/-- Agreement with a jet polynomial modulo the fourth power of X. -/
@[expose] def shows (A : P) (x : Digit ℤ) := ∃ u : P, A = poly x + X^4*u

theorem show_join {A B : P} {x y : Digit ℤ} (h : shows A x) (g : shows B y) :
    shows (A+B) (join x y) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  refine ⟨u+v,?_⟩
  simp only [join,poly,map_add]
  ring

theorem show_fuse {A B : P} {x y : Digit ℤ} (h : shows A x) (g : shows B y) :
    shows (A*B) (fuse x y) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  refine ⟨u*(poly y + X^4*v) + v*poly x +
    C x.k₁*C y.k₃ + C x.k₂*C y.k₂ + C x.k₃*C y.k₁ +
    X*(C x.k₂*C y.k₃ + C x.k₃*C y.k₂) + X^2*C x.k₃*C y.k₃, ?_⟩
  simp only [fuse,poly,map_add,map_mul]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
