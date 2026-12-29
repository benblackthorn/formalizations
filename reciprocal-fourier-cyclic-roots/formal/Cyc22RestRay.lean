module

public import Cyc22FixtureMomentDigits
public import Cyc22RestSigns

/-! Alternating cofactor terms as two triples with identical quadratic coefficient. -/

public section

open Cyc22.Eleven.Fixture.Transport.Cover.Moment renaming e2 → quad

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {R : Type} [CommRing R]

/-- Affine ray with slope given by the negated first index. -/
@[expose] def ray (a i j k v : F) : F := -i*v + a*(j-k)

/-- Sum of the function at three translates of a base point. -/
@[expose] def triple (f : F → R) (u x y z : F) : R := f (u+x) + f (u+y) + f (u+z)

/-- Sum along three cyclically ordered rays with a common translation. -/
@[expose] def turn (f : F → R) (a i j k t v : F) : R :=
  triple f (t*v) (ray a i j k v) (ray a j k i v) (ray a k i j v)

/-- Difference of the two turns obtained by reversing the parameter. -/
@[expose] def gap (f : F → R) (a i j k t v : F) : R :=
  turn f a i j k t v - turn f (-a) i j k t v

/-- Product of the three cyclic ray values. -/
@[expose] def prodRay (a i j k v : F) : F :=
  ray a i j k v * ray a j k i v * ray a k i j v

/-- Scaled product of the three pairwise index differences. -/
@[expose] def link (a i j k : F) : F := 2*a*(i-j)*(i-k)*(j-k)

/-- Quadratic vanishing at the two opposite offsets. -/
@[expose] def holes (a v : F) : F := v^2-a^2

theorem link_ne {a i j k : F} (ha : a ≠ 0) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : link a i j k ≠ 0 := by
  unfold link
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) ha)
    (sub_ne_zero.mpr hij)) (sub_ne_zero.mpr hik)) (sub_ne_zero.mpr hjk)

theorem ray_sum {i j k : F} (h : i+j+k = 0) (a v : F) :
    ray a i j k v + ray a j k i v + ray a k i j v = 0 := by
  unfold ray
  calc
    _ = -(i+j+k)*v := by ring
    _ = 0 := by rw [h, neg_zero, zero_mul]

theorem ray_quad {i j k : F} (h : i+j+k = 0) (a v : F) :
    quad (ray a i j k v) (ray a j k i v) (ray a k i j v) =
      quad i j k * (v^2 + 3*a^2) := by
  have he : k = -(i+j) := by
    calc
      k = (i+j+k) - (i+j) := by ring
      _ = -(i+j) := by rw [h, zero_sub]
  rw [he]
  unfold quad ray
  ring

theorem prod_gap (a i j k v : F) :
    prodRay a i j k v - prodRay (-a) i j k v = link a i j k * holes a v := by
  unfold prodRay ray link holes
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
