module

public import Cyc22EraseLiveThreeRail

public section

/- Compress the two lowest nontrivial tests at common mean into four
   row coefficients. Degree ten is deliberately retained for the last arm. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators Classical
open Moment

/-- Dyad quadratic with its constant term removed. -/
@[expose] def quadForm (p : Dyad) (x : Axis) := x^2-(p.1+p.2)*x
/-- Product of three centered linear forms in a dyad and a key. -/
@[expose] def cubeForm (p : Dyad) (x : Axis) :=
  (2*x-p.1-p.2)*(2*p.1-x-p.2)*(2*p.2-x-p.1)

/-- Four weighted quadratic and cubic sums from the two dyads. -/
@[expose] def coeffs (b : Triad) (r : Dyad) : Axis × Axis × Axis × Axis :=
  (weighted b r (quadForm P),weighted b r (quadForm r),
    weighted b r (cubeForm P),weighted b r (cubeForm r))

/-- Compatibility of the four coefficients with the centered scene invariants. -/
abbrev compared (a : Axis × Axis × Axis × Axis) (d : Scene) :=
  (a.1 * e2 (core (I d.1)) + a.2.1 * e2 (core d.2) = 0 ∧
   a.2.2.2 * e3 (core d.2) - a.2.2.1 * e3 (core (I d.1)) = 0)

/-- Compatibility with at least one of the tabulated column scenes. -/
abbrev anyColumn (a : Axis × Axis × Axis × Axis) :=
  compared a (2,3,4,7) ∨
  compared a (2,3,5,6) ∨
  compared a (2,6,9,10) ∨
  compared a (2,7,8,10) ∨
  compared a (3,2,4,9) ∨
  compared a (3,2,5,8) ∨
  compared a (3,2,6,7) ∨
  compared a (3,4,5,6) ∨
  compared a (3,7,9,10)

theorem at_scene {d : Scene} {a : Axis × Axis × Axis × Axis} (e : Screen d)
    (p : compared a d) : anyColumn a := by
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · left; exact p
  · right; left; exact p
  · right; right; left; exact p
  · right; right; right; left; exact p
  · right; right; right; right; left; exact p
  · right; right; right; right; right; left; exact p
  · right; right; right; right; right; right; left; exact p
  · right; right; right; right; right; right; right; left; exact p
  · right; right; right; right; right; right; right; right; exact p

/-- Symmetric quadratic difference expression for the two dyad keys. -/
@[expose] def dist (p : Dyad) := p.1^2+p.2^2-p.1*p.2

theorem compatible {b s : Triad} {r : Dyad} {y : Axis} (e : Screen (y,s))
    (m : mass (I y) = mass s) (z : sm b r = 0) (c : Cuts b r (I y) s) :
    anyColumn (coeffs b r) := by
  have tilt : mean (I y) - mean s = 0 := by unfold mean; rw [m,sub_self]
  have qa : weighted b r (slice8 r (I y) s) =
      (coeffs b r).1 * e2 (core (I y)) + (coeffs b r).2.1 * e2 (core s) +
      sm b r * (dist P * e2 (core (I y)) + dist r * e2 (core s)) := by
    simp only [coeffs,weighted,tri,sm,slice8,tilt,zero_mul,upperE,E,dist,quadForm]
    ring
  have qb : weighted b r (slice9 r (I y) s) =
      (coeffs b r).2.2.2 * e3 (core s) - (coeffs b r).2.2.1 * e3 (core (I y)) := by
    simp only [coeffs,weighted,tri,slice9,tilt,zero_mul,upperJ,J,cubeForm]
    ring
  rw [z,zero_mul,add_zero] at qa
  exact at_scene e ⟨qa.symm.trans c.1,qb.symm.trans c.2.1⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
