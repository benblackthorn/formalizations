module

public import Cyc22CenteredDeterminant
public import Cyc22SevenMoments

/-!
# An exact nonzero last cofactor through equal-mass integral prices
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Centered

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open CentralFold

/-- Three even terms of the specific minor, with the actual exponents. -/
@[expose] def evenRow (p : Frame) : CoeffRow :=
  coin (p.i*p.a+p.j*p.b+p.k*p.c) 1 +
  coin (p.i*p.b+p.j*p.c+p.k*p.a) 1 +
  coin (p.i*p.c+p.j*p.a+p.k*p.b) 1

/-- The three subtracted odd terms of the same ordered minor. -/
@[expose] def oddRow (p : Frame) : CoeffRow :=
  coin (p.i*p.a+p.j*p.c+p.k*p.b) 1 +
  coin (p.i*p.c+p.j*p.b+p.k*p.a) 1 +
  coin (p.i*p.b+p.j*p.a+p.k*p.c) 1

theorem equal_mass (p : Frame) : massAt (evenRow p) = massAt (oddRow p) := by
  change pairWith (fun _ : F => (1:ℤ)) (evenRow p) =
    pairWith (fun _ : F => (1:ℤ)) (oddRow p)
  rw [evenRow,oddRow]
  simp only [map_add, coin_read]

theorem last_price (q : C22ProjectiveRoot) (u : F) (p : Frame) :
    coM q u p = priceAt q u (evenRow p) - priceAt q u (oddRow p) := by
  have three (x y z : F) :
      capWave q (u*x) * capWave q (u*y) * capWave q (u*z) =
        capWave q (u*(x+y+z)) := by
    rw [← capWave_add, ← capWave_add, mul_add u (x+y) z, mul_add u x y]
  change coM q u p =
    pairWith (fun v : F => capWave q (u*v)) (evenRow p) -
    pairWith (fun v : F => capWave q (u*v)) (oddRow p)
  simp only [coM, triple, turn, three, evenRow, oddRow, map_add, coin_read,
    Int.cast_one, one_mul]

/-- One differing multiplicity suffices at any nonzero product of scales. -/
theorem last_ne (q : C22ProjectiveRoot) {u : F} (hu : u ≠ 0)
    (p : Frame) (key : F) (hkey : evenRow p key ≠ oddRow p key) :
    coM q u p ≠ 0 := by
  rw [last_price, sub_ne_zero]
  intro he
  exact hkey (congrFun ((price_exact q hu (equal_mass p)).mp he) key)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Centered
end
