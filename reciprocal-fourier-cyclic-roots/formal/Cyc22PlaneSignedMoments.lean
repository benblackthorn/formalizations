module

public import Cyc22PlanePhysicalCount

/-! The first two character moments by exact bijections, for arbitrary distinct labels. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem line_sum (a : F) : (∑ x : F, tone (x - a)) = 0 := by
  rw [← tone_sum]
  apply Finset.sum_bij (fun x _ => x - a)
  · exact fun _ _ => Finset.mem_univ _
  · intro x _ y _ e
    simpa only [sub_add_cancel] using congrArg (fun w : F => w + a) e
  · exact fun y _ => ⟨y + a, Finset.mem_univ _, add_sub_cancel_right _ _⟩
  · exact fun _ _ => rfl

theorem quotient_coordinate {u a b x : F} (hx : x ≠ b) :
    (x - a) / (x - b) = u ↔ (u - 1) * x = u * b - a := by
  rw [div_eq_iff (sub_ne_zero.mpr hx)]
  constructor
  · intro e
    calc
      _ = u * (x - b) - (x - a) + (u * b - a) := by ring
      _ = _ := by rw [e, sub_self, zero_add]
  · intro e
    calc
      _ = u * (x - b) - ((u - 1) * x - (u * b - a)) := by ring
      _ = _ := by rw [e, sub_self, sub_zero]

theorem quotient_ne {a b x : F} (hab : a ≠ b) (hx : x ≠ b) :
    (x - a) / (x - b) ≠ 1 := by
  intro e
  have h := (div_eq_iff (sub_ne_zero.mpr hx)).mp e
  rw [one_mul] at h
  exact hab (by simpa only [sub_sub_cancel] using congrArg (fun v : F => x - v) h)

theorem quotient_tone {a b x : F} (hx : x ≠ b) :
    tone (x - a) * tone (x - b) = tone ((x - a) / (x - b)) := by
  have h : tone ((x - a) / (x - b)) * tone (x - b) = tone (x - a) := by
    rw [← tone_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  have e : tone (x - b) * tone (x - b) = 1 := by
    rcases tone_sign (sub_ne_zero.mpr hx) with t | t <;> rw [t] <;> decide
  calc
    _ = (tone ((x - a) / (x - b)) * tone (x - b)) * tone (x - b) := by rw [h]
    _ = _ := by rw [mul_assoc, e, mul_one]

theorem quotient_hit {a b u : F} (hab : a ≠ b) (hu : u ≠ 1) :
    ∃ x, x ≠ b ∧ (x - a) / (x - b) = u := by
  let x := (u * b - a) / (u - 1)
  have e : (u - 1) * x = u * b - a := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hu)
  have h : x ≠ b := by
    intro r
    rw [r, sub_mul, one_mul] at e
    exact hab (by simpa only [sub_sub_cancel] using congrArg (fun z : F => u * b - z) e.symm)
  exact ⟨x, h, (quotient_coordinate h).mpr e⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
