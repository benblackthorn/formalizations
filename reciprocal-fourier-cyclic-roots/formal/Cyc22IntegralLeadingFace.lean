module

public import Cyc22IntegralPhase
public import Cyc22CenteredChart

/-! Recover the original four plus and four minus sites and forbid a shared linear root. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter.Upper

variable {Q : Quad} {f g : Digits} {t r c : F}

/-- Leading relations for the coefficients at digit level zero. -/
structure Leading (Q : Quad) (t r c : F) (f g : Digits) : Prop where
  h : f 0 3 = t
  p : f 0 2 = t ^ 2 + 6
  b : f 0 1 = t ^ 3 + 7 * t
  a : f 0 0 = t ^ 4 + 3 * t ^ 2 - 1
  constant : g 0 0 = -(c * r)
  slope : g 0 1 = c
  live : c ≠ 0
  fifth : t * ((t ^ 2 + 2) * (t ^ 2 + 3)) = 0
  phase : c ^ 2 = phaseSquare t
  sites : ∀ s, quartic t (Q.site s) + (sign s : F) * (c * (Q.site s - r)) = 0

theorem leading (hf : Frames Q f g) (m : Omitted Q t) :
    ∃ r c, Leading Q t r c f g := by
  have e := reverse_data (hf.product m)
  obtain ⟨hh, hp, hb, ha⟩ := e.entries
  have hc := phase_live e.obstruction e.phase
  let c := g 0 1
  let r := -(g 0 0) / c
  have he : g 0 0 = -(c * r) := by
    have h : r * c = -(g 0 0) := div_mul_cancel₀ _ hc
    rw [mul_comm c r, h, neg_neg]
  refine ⟨r, c, hh, hp, hb, ha, he, rfl, hc, e.obstruction, e.phase, ?_⟩
  intro s
  have h := hf.zero_pair s
  rw [hh, hp, hb, ha, he, quart] at h
  change _ + _ * (_ + c * Q.site s) = 0 at h
  rw [quartic]
  linear_combination h

private theorem quartic_roots {z : Fin 4 → F} (hi : Function.Injective z)
    {e : F} (hz : ∀ i, quartic t (z i) + e * (z i - r) = 0)
    (y : F) (hy : quartic t y + e * (y - r) = 0) : ∃ i, z i = y := by
  let a : ℕ → F := fun i =>
    [t ^ 4 + 3 * t ^ 2 - 1 - e * r, t ^ 3 + 7 * t + e, t ^ 2 + 6, t, 1].getD i 0
  have he (x : F) : view a (4 + 1) x = quartic t x + e * (x - r) := by
    rw [view, Finset.sum_range_succ _ 4, Finset.sum_range_succ _ 3,
      Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    simp [a, List.getD, quartic]
    ring
  have hs : (Finset.univ.image z).card = 4 := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  have h : y ∈ Finset.univ.image z := by
    refine recover a hs (by exact one_ne_zero) ?_ y ((he y).trans hy)
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (he _).trans (hz i)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact ⟨i, hi⟩

theorem Leading.plus (l : Leading Q t r c f g) (z : F)
    (hz : quartic t z + c * (z - r) = 0) : ∃ i, Q.plus i = z := by
  refine quartic_roots Q.pinj ?_ z hz
  intro i
  have e := l.sites (Sum.inl i)
  change quartic t (Q.plus i) + ((1 : ℤ) : F) * (c * (Q.plus i - r)) = 0 at e
  simpa only [Int.cast_one, one_mul] using e

theorem Leading.minus (l : Leading Q t r c f g) (z : F)
    (hz : quartic t z - c * (z - r) = 0) : ∃ i, Q.minus i = z := by
  rw [sub_eq_add_neg, ← neg_mul] at hz
  refine quartic_roots Q.minj ?_ z hz
  intro i
  have e := l.sites (Sum.inr i)
  change quartic t (Q.minus i) + ((-1 : ℤ) : F) * (c * (Q.minus i - r)) = 0 at e
  simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] using e

theorem Leading.avoided (l : Leading Q t r c f g) (m : Omitted Q t)
    (hi : Function.Injective Q.site) (hr : r ≠ 0) : (r - t) ^ 2 = 1 := by
  rcases m.covered r hr with h | ⟨s, hs⟩
  · exact h
  have h := l.sites s
  rw [hs, sub_self, mul_zero, mul_zero, add_zero] at h
  obtain ⟨i, hi'⟩ := l.plus r (by rw [h, sub_self, mul_zero, zero_add])
  obtain ⟨j, hj'⟩ := l.minus r (by rw [h, sub_self, mul_zero, sub_zero])
  have he : (Sum.inl i : Side) = Sum.inr j := hi (hi'.trans hj'.symm)
  cases he

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
