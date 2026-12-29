module

public import RFT31P17Template

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

variable {A R : Type} [CommRing A] [CommRing R]

/-- Ring identities for a single ordered row. The geometric sum, not just the
order equation, retains the nontrivial thirteenth root above 2. -/
structure Equations (ξ ω u v : A) (d : ℕ) : Prop where
  third : ξ ^ 3 = 1
  unitSum : ξ + ξ ^ 2 = -1
  time : ω ^ 13 = -1
  inverse : u * v = 1
  order : (u ^ d) ^ 13 = 1
  geom : (∑ i ∈ Finset.range 13, (u ^ d) ^ i) = 0

variable {ξ ω u v : A} {d : ℕ}

theorem Equations.push (e : Equations ξ ω u v d) (f : A →+* R) :
    Equations (f ξ) (f ω) (f u) (f v) d := by
  constructor
  · simpa only [map_pow, map_one] using congrArg f e.third
  · simpa only [map_add, map_pow, map_neg, map_one] using congrArg f e.unitSum
  · simpa only [map_pow, map_neg, map_one] using congrArg f e.time
  · simpa only [map_mul, map_one] using congrArg f e.inverse
  · simpa only [map_pow, map_one] using congrArg f e.order
  · simpa only [map_sum, map_pow, map_zero] using congrArg f e.geom

theorem pull_equations (f : A →+* R) (hf : Function.Injective f)
    (e : Equations (f ξ) (f ω) (f u) (f v) d) : Equations ξ ω u v d := by
  constructor
  · apply hf; rw [map_pow, map_one]; exact e.third
  · apply hf; rw [map_add, map_pow, map_neg, map_one]; exact e.unitSum
  · apply hf; rw [map_pow, map_neg, map_one]; exact e.time
  · apply hf; rw [map_mul, map_one]; exact e.inverse
  · apply hf; rw [map_pow, map_pow, map_one]; exact e.order
  · apply hf
    simp only [map_sum, map_pow, map_zero]
    exact e.geom

theorem mask_reduction (f : A →+* R) (hzero : (26 : R) = 0)
    {S : Finset Time} {z : ℤ}
    (h : (∑ k ∈ S, weight ξ ω u v k) = 26 * (z : A)) :
    (∑ k ∈ S, weight (f ξ) (f ω) (f u) (f v) k) = 0 := by
  have h26 : f 26 = 0 := by
    change f ((26 : ℕ) : A) = 0
    rw [map_natCast]
    exact hzero
  have h' := congrArg f h
  rw [map_sum, map_mul, h26, zero_mul] at h'
  simpa only [map_weight] using h'

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
