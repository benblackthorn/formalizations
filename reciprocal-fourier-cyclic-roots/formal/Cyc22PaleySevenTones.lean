module

public import Cyc22PaleySevenThird
public import Cyc22PaleySignedDigit

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

/-- This line is evaluated on the actual five omissions. No restriction
on a+b, on the presence of zero in Z, or on either coefficient alone. -/
structure ToneFit (q : C22ProjectiveRoot) (a b : F) (Z : Keys)
    (A B C T : ℂ) : Prop where
  an : a ≠ 0
  bn : b ≠ 0
  apart : a ≠ b
  amp : T ≠ 0
  eval : ∀ u ∈ Z, T * (signedDigit u : ℂ) = A + B*capWave q (a*u) + C*capWave q (b*u)

private theorem small_det {B C x y z w : ℂ} (hn : B ≠ 0 ∨ C ≠ 0)
    (h : B*x+C*y=0) (k : B*z+C*w=0) : x*w=y*z := by
  rcases hn with hn|hn
  · apply mul_left_cancel₀ hn
    linear_combination w*h - y*k
  · apply mul_left_cancel₀ hn
    linear_combination x*k - z*h

variable {q : C22ProjectiveRoot} {a b x y z w u v : F} {Z : Keys} {A B C T : ℂ}

theorem ToneFit.compare (h : ToneFit q a b Z A B C T)
    (hn : B ≠ 0 ∨ C ≠ 0)
    (hx : x ∈ Z) (hy : y ∈ Z) (hz : z ∈ Z) (hw : w ∈ Z) (hu : u ∈ Z) (hv : v ∈ Z)
    (hxy : x ≠ y) (he : signedDigit x = signedDigit y)
    (hk : (signedDigit z : ℂ) - (signedDigit w : ℂ) +
      ((signedDigit u : ℂ) - (signedDigit v : ℂ)) = 0) :
    z^2-w^2+(u^2-v^2) = (x+y)*(z-w+(u-v)) := by
  apply shifted_third (q := q) h.an h.bn h.apart hxy
  apply small_det hn
  · have h₁ := h.eval x hx
    rw [he] at h₁
    unfold changeAt
    linear_combination h.eval y hy - h₁
  · unfold changeAt
    linear_combination h.eval w hw - h.eval z hz + h.eval v hv - h.eval u hu + T*hk

theorem ToneFit.equal_sum (h : ToneFit q a b Z A B C T)
    (hn : B ≠ 0 ∨ C ≠ 0) (hx : x ∈ Z) (hy : y ∈ Z) (hz : z ∈ Z) (hw : w ∈ Z)
    (hxy : x ≠ y) (hzw : z ≠ w) (he : signedDigit x = signedDigit y)
    (hk : signedDigit z = signedDigit w) : x+y=z+w := by
  have hs := h.compare hn hx hy hz hw hx hx hxy he (by rw [hk]; ring)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hzw)
  linear_combination -hs

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
