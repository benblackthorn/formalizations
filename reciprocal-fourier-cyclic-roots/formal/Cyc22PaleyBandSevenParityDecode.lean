module

public import Cyc22PaleyBandSevenParityFrames

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

variable {s t : Kind} {k l d e : F} {hd : d ≠ 0} {he : e ≠ 0}

theorem draw_eq (h : (draw s k d hd).points = (draw t l e he).points) :
    k = l ∧ s = t ∧ (d = e ∨ d = -e) ∧
    ((s = .fifth ∨ s = .sixth) → d = e) := by
  have h₀ := congrArg centre h
  have h₁ := congrArg centeredRatio h
  rw [draw_centre,draw_centre] at h₀
  rw [draw_invariant,draw_invariant] at h₁
  have hs := Kind.price_injective h₁
  subst t
  have h₂ : d ^ 2 = e ^ 2 := by
    apply mul_right_cancel₀ s.calibration.1
    rw [← draw_moment s k d hd,← draw_moment s l e he,h]
  refine ⟨h₀,rfl,?_,?_⟩
  · have hf : (d-e)*(d+e) = 0 := by
      calc
        _ = d^2-e^2 := by ring
        _ = _ := sub_eq_zero.mpr h₂
    exact (mul_eq_zero.mp hf).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  · intro ht
    have hu : moment s.frame.points 3 ≠ 0 := by
      intro hz
      have hh := s.calibration.2.2.mp hz
      rcases ht with rfl|rfl <;> cases hh <;> contradiction
    have h₃ : d ^ 3 = e ^ 3 := by
      apply mul_right_cancel₀ hu
      rw [← draw_moment s k d hd,← draw_moment s l e he,h]
    apply mul_left_cancel₀ (pow_ne_zero 2 he)
    calc
      _ = d^3 := by rw [← h₂]; ring
      _ = e^3 := h₃
      _ = _ := by ring

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
