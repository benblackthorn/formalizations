module

public import Cyc22SevenMoments

/-!
# A zero-mass determinant for an arbitrary minority colour E

Columns are P = ω^u + ω^(−u), Q = ω^u − ω^(−u), T = 11[u=0] − 2Σ ω^(ru).
The coefficient vector records the pulse before reducing any moment.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open CentralFold
attribute [local instance] primeFact

/-- Four ordered shifts, with the forward-minus-inverse convention in Q. -/
@[expose] def shifts (u v t : F) (n : ℤ) : CoeffRow :=
  coin (u+v+t) n - coin (u + -v+t) n + coin (-u+v+t) n - coin (-u + -v+t) n

/-- The ordered product P(u)Q(v)T(w). -/
@[expose] def productRow (E : Finset F) (u v w : F) : CoeffRow :=
  shifts u v 0 (pulse w) - ∑ r ∈ E, shifts u v (r*w) 2

/-- The determinant is taken on rows u,v,w in this order. -/
@[expose] def colourMinor (E : Finset F) (u v w : F) : CoeffRow :=
  productRow E u v w + productRow E v w u + productRow E w u v -
    productRow E w v u - productRow E u w v - productRow E v u w

/-- Completed signed transform, including the zero-frequency pulse. -/
@[expose] def transform {R : Type*} [CommRing R] (χ : F → R) (E : Finset F) (w : F) : R :=
  (pulse w : R) - 2 * ∑ r ∈ E, χ (r*w)

private theorem read_shifts {R : Type*} [CommRing R] (χ : F → R)
    (h : ∀ x y, χ (x+y) = χ x * χ y) (u v t : F) (n : ℤ) :
    pairWith χ (shifts u v t n) =
      (χ u + χ (-u)) * (χ v - χ (-v)) * ((n : R) * χ t) := by
  simp only [shifts, map_add, map_sub, coin_read, h]
  ring

private theorem read_product {R : Type*} [CommRing R] (χ : F → R)
    (h : ∀ x y, χ (x+y) = χ x * χ y) (h₀ : χ 0 = 1)
    (E : Finset F) (u v w : F) :
    pairWith χ (productRow E u v w) =
      (χ u + χ (-u)) * (χ v - χ (-v)) * transform χ E w := by
  simp only [productRow, map_sub, map_sum, read_shifts χ h, h₀, Int.cast_ofNat, mul_one]
  rw [← Finset.mul_sum, ← Finset.mul_sum, transform]
  ring

/-- Q has mass zero, even with the full integral pulse. -/
theorem colour_mass (E : Finset F) (u v w : F) : massAt (colourMinor E u v w) = 0 := by
  have hz (i j k : F) : pairWith (fun _ : F => (1 : ℤ)) (productRow E i j k) = 0 := by
    rw [read_product (fun _ => (1 : ℤ)) (fun _ _ => by simp) rfl]
    simp
  change pairWith (fun _ : F => (1 : ℤ)) (colourMinor E u v w) = 0
  simp only [colourMinor, map_add, map_sub, hz, zero_add, sub_zero]

/-- The actual transform lying in the two-hole span annihilates the full integral row. -/
theorem colour_zero (q : C22ProjectiveRoot) (E : Finset F) (a b : ℂ) (u v w : F)
    (hu : transform (capWave q) E u = a * capWave q u + b * capWave q (-u))
    (hv : transform (capWave q) E v = a * capWave q v + b * capWave q (-v))
    (hw : transform (capWave q) E w = a * capWave q w + b * capWave q (-w)) :
    colourMinor E u v w = 0 := by
  have hm : massAt (colourMinor E u v w) = massAt 0 := by rw [colour_mass, map_zero]
  apply (price_exact q one_ne_zero hm).mp
  rw [map_zero]
  change pairWith (fun i : F => capWave q (1*i)) (colourMinor E u v w) = 0
  have he : (fun i : F => capWave q (1*i)) = capWave q := by funext i; rw [one_mul]
  rw [he]
  simp only [colourMinor, map_add, map_sub,
    read_product (capWave q) (capWave_add q) (capWave_zero q), hu, hv, hw]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
