module

public import RFT31LastThirteen
public import RFT31LastActual
public import RFT31HalfAnchor
import Mathlib.Data.Nat.ModEq

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus HalfGuard AnchorSlot

variable {ξ u t ω : ℂ} {a p m k : ℕ} {S : Finset Label} {q : ℤ} {i : Fin 29} {b : Bool}

theorem card_fold (p a : ℕ) (k : Label) :
    col cardMap p a k = col cardMap p a (if k.val%2 = 0 then 0 else 13) := by
  refine Finset.sum_congr rfl ?_
  rintro ⟨h,j⟩ _
  let r : Label := if k.val%2 = 0 then 0 else 13
  rw [card_period (entryAt p a k (h,j)), card_period (entryAt p a r (h,j))]
  apply congrArg cardMap
  have h₁ : 690*k.val ≡ 690*r.val [MOD 60] := by
    have H : ∀ x : Label, (690*x.val)%60 =
        (690*(if x.val%2 = 0 then (0 : Label) else 13).val)%60 := by decide
    exact H k
  exact ((h₁.mul_right h.val).add_right
    (key p a ((j.val+h.val)%26))).add_right (conductor - key p a j.val)

theorem folded_one (hξ : IsPrimitiveRoot ξ conductor) (p : Fin 29) (b : Bool) (a : ℕ)
    (k : Label) : col cardMap (word p b) a k = 1 := by
  have hp := signed_pins (normal_cube hξ) (normal_fourier hξ) (normal_nonzero hξ a) p b
  have ht (j : Label) (m : ℤ)
      (he : transform (normW ξ) (lag (member p b (normU ξ) (ξ^a))) j = (m : ℂ)) :
      col cardMap (word p b) a j = (m : ZMod 13) := by
    have hh : (∑ l ∈ ({j} : Finset Label),
        individual p b (normU ξ) (normW ξ) (ξ^a) l) = (m : ℂ) := by
      rw [Finset.sum_singleton, as_lags (normal_fourier hξ)]
      exact he
    have h := project_labels card_admissible hξ hh
    rwa [Finset.sum_singleton, card_one, mul_one] at h
  rw [card_fold]
  split
  · rw [ht 0 1 (by simpa using hp.2.1)]; decide
  · rw [ht 13 27 (by simpa using hp.2.2)]; decide

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
