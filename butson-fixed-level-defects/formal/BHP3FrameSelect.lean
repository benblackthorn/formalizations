module

public import BHP3FrameSum

public section

/- Separation uses the exact character signs. Every synthesis component
is recovered before using any dimension comparison. -/
namespace BHP3Rect.Paired
open Gauss Spectrum Spectrum.Listed

variable {χ : Phase ℂ} {b : ℂ} {ν : Plane} {f : Tape ℂ}

theorem select (hn : χ.val 1 ≠ 1) (hb : 10*b = 1) (hf : Active χ ν f) (μ : Plane) :
    Q χ b μ f = if ν = μ then f else 0 := by
  funext a
  have he (x : Plane) : f (move (-x) a) = χ.val (pairing ν x) * f a := by
    have hx := hf a (-x)
    have hp : pairing ν (-x) = -pairing ν x := by
      change ν.1*(-x.1) + ν.2*(-x.2) = _
      unfold pairing
      ring1
    rw [hp] at hx
    calc
      _ = (χ.val (pairing ν x) * χ.val (-pairing ν x)) * f (move (-x) a) := by
        rw [← χ.add, add_neg_cancel, χ.zero, one_mul]
      _ = _ := by rw [mul_assoc, ← hx]
  calc
    _ = ((2*b)^2 * ∑ x : Plane, χ.val (pairing ν x) * χ.val (-pairing μ x)) * f a := by
      rw [Q, mul_assoc, Finset.sum_mul]
      apply congrArg ((2*b)^2 * ·)
      apply Finset.sum_congr rfl
      intro x _
      rw [he x]
      ring1
    _ = _ := by
      rw [plane_pair hn hb]
      by_cases h : ν = μ <;> simp [h]

theorem select_all (hn : χ.val 1 ≠ 1) (hb : 10*b = 1) (x : Vec) (s : Tag) :
    Q χ b (address s) (combine χ x) = piece χ s x := by
  calc
    _ = ∑ t : Tag, Q χ b (address s) (piece χ t x) := by
      change Q χ b (address s) (∑ t : Tag, piece χ t x) = _
      funext a
      simp only [Finset.sum_apply, Q]
      rw [← Finset.mul_sum]
      apply congrArg ((2*b)^2 * ·)
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ t : Tag, if t = s then piece χ t x else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [select hn hb (piece_fiber hn t x).1]
      have ht : address t = address s ↔ t = s := address_injective.eq_iff
      simp only [ht]
    _ = _ := by simp

theorem intoW_injective (hn : χ.val 1 ≠ 1) (hb : 10*b = 1) :
    Function.Injective (intoW hn) := by
  intro x y h
  have e : combine χ x = combine χ y := congrArg Subtype.val h
  apply pieces_inj χ hb
  intro t
  rw [← select_all hn hb x t, ← select_all hn hb y t, e]

end BHP3Rect.Paired
