module

public import Cyc22EraseFourJetTest

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Four labelled points with a distinguished base. -/
structure Points (R : Type*) where
  /-- Distinguished base point used for the jumps. -/
  o : R
  /-- First point after the distinguished base. -/
  a : R
  /-- Second point after the distinguished base. -/
  b : R
  /-- Third point after the distinguished base. -/
  c : R

namespace Points
variable {R : Type*} [CommRing R] (u : Points R)

/-- Sum of the four labelled points. -/
@[expose] def sum := u.o + u.a + u.b + u.c
/-- Second elementary symmetric polynomial of the four points. -/
@[expose] def e2 := u.o*u.a + u.o*u.b + u.o*u.c + u.a*u.b + u.a*u.c + u.b*u.c
/-- Third elementary symmetric polynomial of the four points. -/
@[expose] def e3 := u.o*u.a*u.b + u.o*u.a*u.c + u.o*u.b*u.c + u.a*u.b*u.c
/-- Product of all four labelled points. -/
@[expose] def e4 := u.o*u.a*u.b*u.c
/-- Quadratic invariant formed from the sum and second elementary symmetric polynomial. -/
@[expose] def second := 8*u.e2 - 3*u.sum^2
/-- Cubic invariant formed from the first three elementary symmetric polynomials. -/
@[expose] def third := 8*u.e3 - 4*u.sum*u.e2 + u.sum^3
/-- Product of the six pairwise differences in label order. -/
@[expose] def vand := (u.a-u.o)*(u.b-u.o)*(u.c-u.o)*(u.b-u.a)*(u.c-u.a)*(u.c-u.b)

/-- Selected nonbase point of the quadruple. -/
@[expose] def node (i : Key) : R := slot u.a u.b u.c i
/-- Differences of powers of the nonbase points from the base power. -/
@[expose] def jump (n : ℕ) : Vec R := fun i => u.node i ^ n - u.o ^ n

/-- Alternating determinant of three vectors of power differences. -/
@[expose] def alt (i k h : ℕ) : R := bracket 0 1 2 (u.jump i) (u.jump k) (u.jump h)

theorem base : u.alt 1 2 3 = u.vand := by
  have node0 : u.node 0 = u.a := rfl
  have node1 : u.node 1 = u.b := rfl
  have node2 : u.node 2 = u.c := rfl
  simp only [alt,bracket,cubic,jump,node0,node1,node2,vand]
  ring

theorem at_root (x : R)
    (h : x = u.o ∨ x = u.a ∨ x = u.b ∨ x = u.c) (n : ℕ) :
    x^(n+4) = u.sum*x^(n+3) - u.e2*x^(n+2) + u.e3*x^(n+1) - u.e4*x^n := by
  have e : x^4 = u.sum*x^3 - u.e2*x^2 + u.e3*x - u.e4 := by
    rcases h with rfl | rfl | rfl | rfl <;> unfold sum e2 e3 e4 <;> ring
  rw [pow_add, e, pow_add, pow_add, pow_add]
  ring

theorem step (n : ℕ) (i : Key) :
    u.jump (n+4) i =
      u.sum*u.jump (n+3) i - u.e2*u.jump (n+2) i +
      u.e3*u.jump (n+1) i - u.e4*u.jump n i := by
  have a : u.node i = u.o ∨ u.node i = u.a ∨ u.node i = u.b ∨ u.node i = u.c := by
    unfold node slot
    split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  unfold jump
  rw [u.at_root _ a n,u.at_root _ (Or.inl rfl) n]
  ring

theorem recurrence (i j n : ℕ) :
    u.alt i j (n+4) =
      u.sum*u.alt i j (n+3) - u.e2*u.alt i j (n+2) +
      u.e3*u.alt i j (n+1) - u.e4*u.alt i j n := by
  simp only [alt,bracket,cubic,step u n]
  ring
end Points

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
