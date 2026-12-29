module

public import Cyc22PaleySevenFourVieta
public import Cyc22PaleySevenFourCut

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

/- Coefficients of (Z²+uZ+h)·Q, Q monic of degree six.
The degree-six and degree-seven terms cancel without inverting Q(1). -/
namespace Derived

variable {K : Type} [CommRing K] (u v r s t m : K)

/-- Squared first coefficient less the second coefficient. -/
abbrev h := u^2-v

/-- Constant term from the auxiliary quadratic expression and the last parameter. -/
abbrev a := h u v*m
/-- Linear term combining the first and last parameters with the quadratic correction. -/
abbrev b := u*m-h u v*t
/-- Quadratic term from the last three parameters and the quadratic correction. -/
abbrev c := m-u*t+h u v*s
/-- Cubic term of the derived septet polynomial. -/
abbrev d := -t+u*s-h u v*r
/-- Fourth-degree term of the derived septet polynomial. -/
abbrev e := s-u*r+h u v*v
/-- Fifth-degree term of the derived septet polynomial. -/
abbrev f := -r+u*v-h u v*u

/-- Signed combination of the six derived terms with a final subtraction of one. -/
@[expose] def signed : K :=
  a u v m + b u v t m - c u v s t m - d u v r s t + e u v r s + f u v r - 1

theorem product (z : K) :
    z^8+f u v r*z^5+e u v r s*z^4+d u v r s t*z^3+
      c u v s t m*z^2+b u v t m*z+a u v m =
    (z^2+u*z+h u v)*(z^6-u*z^5+v*z^4-r*z^3+s*z^2-t*z+m) := by
  unfold a b c d e f h
  ring

end Derived

namespace Septet

open Derived

theorem forced (L : Septet) (q : C22ProjectiveRoot) (y : Six)
    (hc : y.sites.card = 6) (hl : L.live) (hz : L.clears q y.sites)
    (hs : L.sign = 0) :
    let p := capWave q
    signed (y.e1 p) (y.e2 p) (y.e3 p) (y.e4 p) (y.e5 p) (y.e6 p) = 0 := by
  let p := capWave q
  let u := y.e1 p
  let v := y.e2 p
  let r := y.e3 p
  let s := y.e4 p
  let t := y.e5 p
  let m := y.e6 p
  have hn := L.top hc hl hz
  have he := cut_six (q := q) hc (L.a-L.w*Derived.a u v m) (L.b-L.w*Derived.b u v t m)
    (L.c-L.w*Derived.c u v s t m) (L.d-L.w*Derived.d u v r s t)
    (L.e-L.w*Derived.e u v r s) (L.f-L.w*Derived.f u v r) (by
      intro x hx
      have h₁ := hz x hx
      have h₂ := product u v r s t m (p x)
      have h₃ : (p x)^6-u*(p x)^5+v*(p x)^4-r*(p x)^3+s*(p x)^2-t*p x+m = 0 :=
        y.vanishes p hx
      rw [value] at h₁
      rw [h₃,mul_zero] at h₂
      dsimp only [p] at h₂
      linear_combination h₁ - L.w*h₂)
  obtain ⟨ha,hb,hc',hd,he',hf⟩ := he
  change signed u v r s t m = 0
  apply mul_left_cancel₀ hn
  rw [signed,mul_zero]
  rw [sign] at hs
  linear_combination hs - ha - hb + hc' + hd - he' - hf

end Septet

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
