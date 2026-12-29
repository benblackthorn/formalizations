module

public import RFT31FifthFrame
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {F G : Presentation} {z a t : ℂ} {r : Bool}

theorem atOne (hG : short G) (b : Bool) (j : Time) : (G 1 b j) ^ 6 = 1 := by
  obtain ⟨c,e,hc,_,_,h⟩ := entry hG b j
  dsimp only at h
  rw [h 1 norm_one, one_zpow, mul_one, hc]

theorem neverZero (hF : short F) (ha : ‖a‖ = 1) (b : Bool) (j : Time) :
    F a b j ≠ 0 := by
  obtain ⟨c,e,hc,_,_,h⟩ := entry hF b j
  have hn : a ≠ 0 := by
    intro h0
    simp [h0] at ha
  have hc' : c ≠ 0 := by
    intro h0
    simp [h0] at hc
  dsimp only at h
  rw [h a ha]
  exact mul_ne_zero hc' (zpow_ne_zero _ hn)

/-- Reach each original time in either orientation; the anchor survives. -/
theorem undoSample {x : Row} (hn : ∀ i, x i ≠ 0) (hx : x 0 = 1)
    (u : Timeˣ) (s : Time) (v : Bool) (h : ∀ j, (sample u s v x j) ^ 6 = 1) :
    ∀ i, (x i) ^ 6 = 1 := by
  have he : ∀ i, (x i) ^ 6 = (x s) ^ 6 := by
    intro i
    cases v
    · let j := (↑(u⁻¹) : Time) * (i - s)
      have hj : s + (u : Time) * j = i := by
        rw [show (u : Time) * j = i - s from u.mul_inv_cancel_left (i - s),
          add_comm, sub_add_cancel]
      have hh := h j
      change (x (s + (u : Time) * j) / x s) ^ 6 = 1 at hh
      rw [hj, div_pow] at hh
      exact (div_eq_one_iff_eq (pow_ne_zero _ (hn s))).mp hh
    · let j := (↑(u⁻¹) : Time) * (s - i)
      have hj : s - (u : Time) * j = i := by
        rw [show (u : Time) * j = s - i from u.mul_inv_cancel_left (s - i), sub_sub_cancel]
      have hh := h j
      change (x s / x (s - (u : Time) * j)) ^ 6 = 1 at hh
      rw [hj, div_pow] at hh
      exact ((div_eq_one_iff_eq (pow_ne_zero _ (hn i))).mp hh).symm
  intro i
  rw [he i, ← he 0, hx, one_pow]

theorem recover (hF : short F) (hG : short G) (h : rotating F G a r) :
    ∀ b i, F a b i ^ 6 = 1 := by
  obtain ⟨g,hg⟩ := h.2 1 norm_one
  have ht : twist a r 1 = a := by cases r <;> simp [twist]
  rw [ht] at hg
  intro b
  let u := toggle g.swap b
  have hu : toggle g.swap u = b := by
    unfold u
    cases g.swap <;> cases b <;> rfl
  apply undoSample (neverZero hF h.1 b) (hF.1 a h.1 b) g.time (g.shift u) (g.rev u)
  intro j
  have hh := atOne hG u j
  rw [hg, view, hu] at hh
  exact hh

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
