module

public import Cyc22IntegralProduct

/-! Both row fibres and the large complementary set, with the leading trace retained. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

private theorem exact_roots {W : Keys} {n : ℕ} (hc : W.card = n) :
    ∃ a : ℕ → F, ProductData W n a ∧ ∀ z : F, z ∈ W ↔ view a (n + 1) z = 0 := by
  obtain ⟨a, ha⟩ := product_data W
  rw [hc] at ha
  exact ⟨a, ha, fun z => ⟨ha.zeros z, recover a hc (by rw [ha.top]; exact one_ne_zero)
    ha.zeros z⟩⟩

theorem cubic {V : Keys} (hv : V.card = 3) :
    ∃ E J : F, ∀ x : F, x ∈ V ↔ x ^ 3 = total V * x ^ 2 - E * x + J := by
  obtain ⟨a, p, he⟩ := exact_roots hv
  have hp : a 2 = -total V := p.trace (by decide)
  refine ⟨a 1, -(a 0), fun x => ?_⟩
  rw [he, view_step _ 3, view_step _ 2, view_step _ 1, view_one, hp, p.top]
  constructor <;> intro e <;> linear_combination e

theorem sextic {U : Keys} (hu : U.card = 6) :
    ∃ u v w A B : F, ∀ x : F, x ∈ U ↔ x ^ 6 = total U * x ^ 5 - u * x ^ 4 +
      v * x ^ 3 - w * x ^ 2 + A * x - B := by
  obtain ⟨a, p, he⟩ := exact_roots hu
  have hp : a 5 = -total U := p.trace (by decide)
  refine ⟨a 4, -(a 3), a 2, -(a 1), a 0, fun x => ?_⟩
  rw [he, view_step _ 6, view_step _ 5, view_step _ 4, view_step _ 3,
    view_step _ 2, view_step _ 1, view_one, hp, p.top]
  constructor <;> intro e <;> linear_combination e

theorem quintic {W : Keys} (hw : W.card = 5) (hz : total W = 0) :
    ∃ k l m D : F, ∀ x ∈ W, x ^ 5 + k * x ^ 3 + l * x ^ 2 + m * x + D = 0 := by
  obtain ⟨a, p, he⟩ := exact_roots hw
  have hp : a 4 = -total W := p.trace (by decide)
  refine ⟨a 3, a 2, a 1, a 0, fun x hx => ?_⟩
  have h := (he x).mp hx
  rw [view_step _ 5, view_step _ 4, view_step _ 3,
    view_step _ 2, view_step _ 1, view_one, hp, p.top, hz] at h
  linear_combination h

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
