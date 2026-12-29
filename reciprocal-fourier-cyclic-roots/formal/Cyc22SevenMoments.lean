module

public import Cyc22SevenQuartic
public import Cyc22DigitsLabelCentralFlatVector
public import Cyc22CapWave

/-!
# Integral signed rows for the symmetric four-colour obstruction

The two hole columns are P and Q. The third column is the transform of
the completed sign vector plus 4P. The alternating integral row has zero
mass before any reduction. Its raw fifth moment and its Taylor coefficient
have opposite signs at eleven.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open CentralFold
attribute [local instance] primeFact

/-- An integral coefficient at one frequency. -/
@[expose] def coin (r : F) (n : ℤ) : CoeffRow := fun i => if i = r then n else 0

/-- The full-field contribution at frequency zero must be retained before reduction. -/
@[expose] def pulse (w : F) : ℤ := if w = 0 then 11 else 0

/-- Price of +1 outside ±2, ±3 and −1 on those four sites. -/
@[expose] def signedPrice {R : Type*} [CommRing R] (χ : F → R) (w : F) : R :=
  (pulse w : R) - 2 * (χ (2*w) + χ (-(2*w)) + χ (3*w) + χ (-(3*w)))

/-- Integral row for the translate by t of H(w) = T(w) + 4P(w). -/
@[expose] def shiftedH (w t : F) : CoeffRow :=
  coin t (pulse w) - coin (t + 2*w) 2 - coin (t + -(2*w)) 2 -
    coin (t + 3*w) 2 - coin (t + -(3*w)) 2 + coin (t + w) 4 + coin (t + -w) 4

/-- The four signed shifts in P(u)Q(v)H(w), with Q(v) oriented forward minus inverse. -/
@[expose] def box (u v w : F) : CoeffRow :=
  shiftedH w (u + v) - shiftedH w (u + -v) +
    shiftedH w (-u + v) - shiftedH w (-u + -v)

/-- Alternating coefficient vector of the three ordered rows and columns P,Q,H. -/
@[expose] def signedMinor (u v w : F) : CoeffRow :=
  box u v w + box v w u + box w u v - box w v u - box u w v - box v u w

/-- A single charge paired against an arbitrary row. -/
theorem coin_read {R : Type*} [CommRing R] (χ : F → R) (r : F) (n : ℤ) :
    pairWith χ (coin r n) = (n : R) * χ r := by
  rw [pair_eval, Finset.sum_eq_single r]
  · simp [coin]
  · intro i _ hi
    simp [coin, hi]
  · simp

private theorem shifted_read {R : Type*} [CommRing R] (χ : F → R)
    (add : ∀ x y, χ (x+y) = χ x * χ y) (w t : F) :
    pairWith χ (shiftedH w t) =
      χ t * (signedPrice χ w + 4 * (χ w + χ (-w))) := by
  simp only [shiftedH, map_add, map_sub, coin_read, Int.cast_ofNat, add, signedPrice]
  ring

private theorem box_read {R : Type*} [CommRing R] (χ : F → R)
    (add : ∀ x y, χ (x+y) = χ x * χ y) (u v w : F) :
    pairWith χ (box u v w) =
      (χ u + χ (-u)) * (χ v - χ (-v)) * (signedPrice χ w + 4 * (χ w + χ (-w))) := by
  simp only [box, map_add, map_sub, shifted_read χ add, add]
  ring

/-- Equal-mass comparison is valid on the integral row, including when u, v or w is zero. -/
theorem signed_mass (u v w : F) : massAt (signedMinor u v w) = 0 := by
  have hz (a b c : F) : pairWith (fun _ : F => (1 : ℤ)) (box a b c) = 0 := by
    rw [box_read (fun _ => (1 : ℤ)) (fun _ _ => by simp)]
    simp
  change pairWith (fun _ : F => (1 : ℤ)) (signedMinor u v w) = 0
  simp only [signedMinor, map_add, map_sub, hz, zero_add, sub_zero]

/-- The translated raw fifth moment is 3tw⁴. This is before the P,Q differences. -/
theorem shifted_fifth (w t : F) :
    pairWith (fun i : F => i^5) (shiftedH w t) = 3*t*w^4 := by
  have hp : (pulse w : F) = 0 := by
    by_cases h : w = 0
    · rw [pulse, ite_eq_left h]
      decide
    · rw [pulse, ite_eq_right h, Int.cast_zero]
  have h11 : (11 : F) = 0 := by decide
  simp only [shiftedH, map_add, map_sub, coin_read, Int.cast_ofNat, hp, zero_mul]
  calc
    _ = 3*t*w^4 - 11*(40*t^3*w^2 + 173*t*w^4) := by ring
    _ = _ := by rw [h11, zero_mul, sub_zero]

private theorem box_fifth (u v w : F) :
    pairWith (fun i : F => i^5) (box u v w) = v*w^4 := by
  simp only [box, map_add, map_sub, shifted_fifth]
  calc
    _ = v*w^4 + 11*(v*w^4) := by ring
    _ = _ := by rw [show (11 : F) = 0 by decide, zero_mul, add_zero]

/-- The fifth raw moment in the specified row order is the positive quartic minor. -/
theorem signed_fifth (u v w : F) :
    pairWith (fun i : F => i^5) (signedMinor u v w) = quarticMinor u v w := by
  simp only [signedMinor, map_add, map_sub, box_fifth, quarticMinor]
  ring

private theorem paid_zero (q : C22ProjectiveRoot) (a b : ℂ) (u v w : F)
    (hu : signedPrice (capWave q) u = a * capWave q u + b * capWave q (-u))
    (hv : signedPrice (capWave q) v = a * capWave q v + b * capWave q (-v))
    (hw : signedPrice (capWave q) w = a * capWave q w + b * capWave q (-w)) :
    priceAt q 1 (signedMinor u v w) = 0 := by
  change pairWith (fun i : F => capWave q (1*i)) (signedMinor u v w) = 0
  have he : (fun i : F => capWave q (1*i)) = capWave q := by
    funext i
    rw [one_mul]
  rw [he]
  simp only [signedMinor, map_add, map_sub, box_read (capWave q) (capWave_add q), hu, hv, hw]
  ring

/-- Two missing values cannot explain the signed transform on four omitted sites. -/
theorem two_holes_impossible (q : C22ProjectiveRoot) (M : Finset F) (hM : M.card = 7)
    (y d : F) (hd : d ≠ 0) (a b : ℂ)
    (h : ∀ x ∉ M, signedPrice (capWave q) (d*(y-x)) =
      a * capWave q (d*(y-x)) + b * capWave q (-(d*(y-x)))) : False := by
  obtain ⟨x, hx, z, hz, t, ht, hne⟩ := omitted_quartic M hM y d hd
  let u := d*(y-x)
  let v := d*(y-z)
  let w := d*(y-t)
  have hm : massAt (signedMinor u v w) = massAt 0 := by
    rw [signed_mass, map_zero]
  have hp : priceAt q 1 (signedMinor u v w) = priceAt q 1 0 := by
    rw [map_zero]
    exact paid_zero q a b u v w (h x hx) (h z hz) (h t ht)
  have he : signedMinor u v w = 0 := (price_exact q one_ne_zero hm).mp hp
  apply hne
  change quarticMinor u v w = 0
  rw [← signed_fifth, he, map_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
