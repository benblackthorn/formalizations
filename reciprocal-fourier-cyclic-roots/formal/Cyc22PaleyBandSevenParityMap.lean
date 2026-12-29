module

public import Cyc22PaleyBandSevenParityCycle
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

variable (p : Panel)

/-- Panel transported by an injective affine transformation. -/
@[expose] def Panel.move (b a : F) (ha : a ≠ 0) : Panel := by
  let f : F → F := fun x => b + a*x
  have hi : Function.Injective f := affine_inj ha b
  exact ⟨f p.a,f p.b,f p.c,f p.d,hi.ne p.ab,hi.ne p.ac,hi.ne p.ad,
    hi.ne p.bc,hi.ne p.bd,hi.ne p.cd⟩

theorem Panel.points_move (b a : F) (ha : a ≠ 0) :
    (p.move b a ha).points = p.points.image (fun x => b + a*x) := by
  simp only [Panel.points,Panel.move,Finset.image_insert,Finset.image_singleton]

theorem Panel.move_move (b a c d : F) (ha : a ≠ 0) (hd : d ≠ 0) :
    ((p.move b a ha).move c d hd).points =
      (p.move (c+d*b) (d*a) (mul_ne_zero hd ha)).points := by
  rw [Panel.points_move,Panel.points_move,Panel.points_move,Finset.image_image]
  exact Finset.image_congr fun x _ => by simp only [Function.comp_apply]; ring

theorem Panel.total_move (b a : F) (ha : a ≠ 0) :
    (p.move b a ha).total = 4*b + a*p.total := by
  simp only [Panel.total,Panel.move]
  ring

theorem Panel.sum (f : F → F) :
    (∑ x ∈ p.points, f x) = f p.a + f p.b + f p.c + f p.d := by
  have ha : p.a ∉ ({p.b,p.c,p.d} : Keys) := by simp [p.ab,p.ac,p.ad]
  have hb : p.b ∉ ({p.c,p.d} : Keys) := by simp [p.bc,p.bd]
  have hc : p.c ∉ ({p.d} : Keys) := by simp [p.cd]
  rw [Panel.points,Finset.sum_insert ha,Finset.sum_insert hb,
    Finset.sum_insert hc,Finset.sum_singleton]
  ring

/-- Triple of the residue sum, the mean for a four-point set. -/
@[expose] def centre (S : Keys) : F := 3 * ∑ x ∈ S, x

/-- Power sum about the four-point center. -/
@[expose] def moment (S : Keys) (n : ℕ) : F :=
  ∑ x ∈ S, (x-centre S)^n

theorem Panel.centre (p : Panel) :
    Parity.centre p.points = 3 * p.total := by
  rw [Parity.centre,p.sum (fun x => x),Panel.total]

theorem Panel.centre_move (b a : F) (ha : a ≠ 0) :
    Parity.centre (p.move b a ha).points = b + a * Parity.centre p.points := by
  rw [Panel.centre,Panel.centre,Panel.total_move]
  calc
    _ = b + a * (3 * p.total) + 11 * b := by ring
    _ = _ := by rw [show (11 : F) = 0 by decide,zero_mul,add_zero]

theorem Panel.moment_move (b a : F) (ha : a ≠ 0) (n : ℕ) :
    moment (p.move b a ha).points n = a^n * moment p.points n := by
  unfold moment
  rw [p.centre_move,p.points_move,Finset.sum_image (affine_inj ha b).injOn,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_pow]
  exact congrArg (fun t : F => t^n) (by ring)

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
