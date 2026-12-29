module

public import Cyc22IntegralCubic

/-! The six-by-five complementary product is the whole prime-field polynomial. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

variable {U V : Keys} {u v w A B E J : F}

/-- Four coefficient conditions for complementary factors in degrees six through three. -/
structure Complement (u v w A B D : F) : Prop where
  sixth : D - A + 2 * u * v = 0
  fifth : B + u * (u ^ 2 - w) - v ^ 2 - w * u = 0
  fourth : u * D - v * (u ^ 2 - w) + w * v + A * u = 0
  third : -v * (D + A) + w * (u ^ 2 - w) - u * B = 0

private theorem prod_zero (h : Rows U V u v w A B E J)
    {k l m D : F} (hc : ∀ x ∈ Uᶜ, x ^ 5 + k * x ^ 3 + l * x ^ 2 + m * x + D = 0)
    (x : F) :
    (x ^ 6 + u * x ^ 4 - v * x ^ 3 + w * x ^ 2 - A * x + B) *
      (x ^ 5 + k * x ^ 3 + l * x ^ 2 + m * x + D) = 0 := by
  by_cases hx : x ∈ U
  · apply mul_eq_zero.mpr
    left
    linear_combination ((h.large _).mp hx)
  · rw [hc x (Finset.mem_compl.mpr hx), mul_zero]

theorem Rows.product (h : Rows U V u v w A B E J) (hu : U.card = 6) :
    ∃ D : F, Complement u v w A B D := by
  obtain ⟨k, l, m, D, hc⟩ := h.complement hu
  have hn : 10 ≤ (Finset.univ : Keys).card := by
    rw [Finset.card_univ, ZMod.card]
    decide
  have eq : ∀ x ∈ (Finset.univ : Keys),
      B * D + (B * m - A * D + 1) * x +
      (B * l - A * m + w * D) * x ^ 2 +
      (B * k - A * l + w * m - v * D) * x ^ 3 +
      (u * D - v * m + w * l - A * k) * x ^ 4 +
      (B + u * m - v * l + w * k) * x ^ 5 +
      (D - A + u * l - v * k) * x ^ 6 +
      (m + w + u * k) * x ^ 7 + (l - v) * x ^ 8 + (k + u) * x ^ 9 = 0 := by
    intro x _
    have hz : x ^ 11 = x := (by decide : ∀ i : F, i ^ 11 = i) x
    linear_combination prod_zero h hc x - hz
  obtain ⟨_, _, _, h3, h4, h5, h6, h7, h8, h9⟩ := test10 hn eq
  have hk : k = -u := by linear_combination h9
  have hl : l = v := sub_eq_zero.mp h8
  rw [hk] at h7
  have hm : m = u ^ 2 - w := by linear_combination h7
  rw [hk, hl] at h6
  rw [hm, hl, hk] at h5 h4 h3
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · linear_combination h6
  · linear_combination h5
  · linear_combination h4
  · linear_combination h3

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
