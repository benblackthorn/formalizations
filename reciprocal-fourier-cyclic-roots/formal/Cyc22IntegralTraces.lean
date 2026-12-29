module

public import Cyc22IntegralEarly
public import Cyc22IntegralRoots

/-! The order-one equality compares two actual traces, not two independently centered fibres. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter

/-- Factorial of the selected nonnegative integer. -/
@[expose] def fac (n : ℕ) : F := n.factorial

variable {Q : Quad} {f g : Digits} {H L u v w A B E J : F}

theorem large_first (h : LargeLaw f H u v w A B) :
    720 * f 1 5 = H * (120 * f 0 4) := by
  have e := h 0 1 (by decide) (by decide)
  change fac 6 * f 1 5 = H * (fac 5 * f 0 4) - u * 0 + v * 0 -
    w * 0 + A * 0 - B * 0 at e
  rw [show fac 6 = 720 by decide, show fac 5 = 120 by decide] at e
  linear_combination e

theorem small_first (h : SmallLaw g L E J) :
    6 * g 1 2 = L * (2 * g 0 1) := by
  have e := h 0 1 (by decide) (by decide)
  change fac 3 * g 1 2 = L * (fac 2 * g 0 1) - E * 0 + J * 0 at e
  rw [show fac 3 = 6 by decide, show fac 2 = 2 by decide] at e
  linear_combination e

theorem equal_means (a : LargeLaw f H u v w A B) (b : SmallLaw g L E J)
    (e : Early f g) (ht : f 0 4 = 1) (hc : g 0 1 ≠ 0) :
    H = 2 * L := by
  have ha := large_first a
  rw [ht] at ha
  apply mul_left_cancel₀ (show (120 : F) ≠ 0 by decide)
  apply mul_right_cancel₀ hc
  linear_combination -(g 0 1) * ha + 120 * small_first b + 720 * e.firstTop

theorem zero_means (a : LargeLaw f H u v w A B) (b : SmallLaw g L E J)
    (e : Early f g) (ht : f 0 4 = 1) (hc : g 0 1 ≠ 0)
    (hm : H + L = 0) : H = 0 ∧ L = 0 := by
  have he := equal_means a b e ht hc
  have hz : L = 0 := by
    apply mul_left_cancel₀ (show (3 : F) ≠ 0 by decide)
    linear_combination hm - he
  rw [hz, mul_zero] at he
  exact ⟨he, hz⟩

/-- Sextic and cubic descriptions of the two row sets with centered large set. -/
structure Rows (U V : Keys) (u v w A B E J : F) : Prop where
  large : ∀ x : F, x ∈ U ↔ x ^ 6 = 0 * x ^ 5 - u * x ^ 4 +
    v * x ^ 3 - w * x ^ 2 + A * x - B
  small : ∀ x : F, x ∈ V ↔ x ^ 3 = 0 * x ^ 2 - E * x + J
  centered : total U = 0

theorem traced {p : Masks} {t d r c : F}
    (h : Aligned p Q t d f g) (l : Leading Q t r c f g) :
    ∃ u v w A B E J : F, Rows (cuts p.1 0) (cuts p.1 1) u v w A B E J ∧
      LargeLaw f 0 u v w A B ∧ SmallLaw g 0 E J := by
  obtain ⟨u₂, v₂, w₂, a, b, ha⟩ := sextic h.record.layout.large
  obtain ⟨e, j, hb⟩ := cubic h.record.layout.small
  have x := h.record.large (total (cuts p.1 0)) u₂ v₂ w₂ a b (fun i => (ha i).mp)
  have y := h.record.small (total (cuts p.1 1)) e j (fun i => (hb i).mp)
  have hh := early h.record.frames h.tracks.site_injective
  have hc : g 0 1 ≠ 0 := by rw [l.slope]; exact l.live
  obtain ⟨hs, ht⟩ := zero_means x y hh h.record.frames.top hc h.rowSum
  rw [hs] at ha x
  rw [ht] at hb y
  exact ⟨u₂, v₂, w₂, a, b, e, j, ⟨ha, hb, hs⟩, x, y⟩

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
