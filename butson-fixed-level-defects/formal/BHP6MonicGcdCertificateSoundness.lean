module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Content

public section

namespace BHP6.PolynomialCertificate

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- Two exact divisibility identities and one Bézout identity suffice;
no Euclidean algorithm or determinant evaluations enter this proof. -/
theorem monic_gcd_of_quotient_bezout
    {p q g a b u v : K[X]} (hg : g.Monic)
    (hp : p = g*a) (hq : q = g*b) (bez : u*a + v*b = 1) :
    gcd p q = g := by
  have hgcd : g ∣ gcd p q := dvd_gcd ⟨a, hp⟩ ⟨b, hq⟩
  have hsum : u*p + v*q = g := by
    calc
      u*p + v*q = g*(u*a + v*b) := by rw [hp, hq]; ring
      _ = g := by rw [bez, mul_one]
  have hpu : gcd p q ∣ u*p := by
    obtain ⟨c, hc⟩ := gcd_dvd_left p q
    refine ⟨u*c, ?_⟩
    calc
      u*p = u*(gcd p q*c) := congrArg (fun s : K[X] => u*s) hc
      _ = gcd p q*(u*c) := by ring
  have hqv : gcd p q ∣ v*q := by
    obtain ⟨c, hc⟩ := gcd_dvd_right p q
    refine ⟨v*c, ?_⟩
    calc
      v*q = v*(gcd p q*c) := congrArg (fun s : K[X] => v*s) hc
      _ = gcd p q*(v*c) := by ring
  have hdiv : gcd p q ∣ g := by
    rw [← hsum]
    exact dvd_add hpu hqv
  exact (gcd_eq_normalize hdiv hgcd).trans hg.normalize_eq_self

/-- Equivalent denominator-cleared witness: d≠0, so multiplying both
multipliers by the inverse of the constant polynomial C(d) clears d. -/
theorem monic_gcd_of_scaled_quotient_bezout
    {p q g a b u v : K[X]} {d : K} (hd : d ≠ 0) (hg : g.Monic)
    (hp : p = g*a) (hq : q = g*b) (bez : u*a + v*b = C d) :
    gcd p q = g := by
  have hone : C (d⁻¹) * C d = (1 : K[X]) := by
    rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  have hbez : (C (d⁻¹)*u)*a + (C (d⁻¹)*v)*b = 1 := by
    calc
      _ = C (d⁻¹) * (u*a + v*b) := by ring
      _ = 1 := by rw [bez, hone]
  exact monic_gcd_of_quotient_bezout hg hp hq hbez

end BHP6.PolynomialCertificate
