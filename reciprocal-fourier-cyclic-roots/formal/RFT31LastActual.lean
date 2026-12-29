module

public import RFT31LastRoots
public import RFT31SlotProfile
public import RFT31LastApply
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus HalfGuard AnchorSlot

variable {ξ u t ω : ℂ} {a p m k : ℕ} {S : Finset Label} {q : ℤ} {i : Fin 29} {b : Bool}

theorem monomial_at (hξ : IsPrimitiveRoot ξ conductor) (a p : ℕ) (k h j : Label) :
    ξ ^ entryAt p a k (h,j) =
    character (normW ξ) k h *
      (shore p (normU ξ) (ξ^a) (j+h) / shore p (normU ξ) (ξ^a) j) := by
  change ξ ^ (690*k.val*h.val + key p a ((j.val+h.val)%26) +
    (conductor - key p a j.val)) = _
  rw [← ZMod.val_add, pow_add, pow_add ξ (690*k.val*h.val),
    inverse_part hξ _ (Nat.mod_lt _ (by decide : 0 < conductor)), read_key hξ, read_key hξ,
    pow_mul ξ (690*k.val), pow_mul ξ 690, mul_assoc, ← div_eq_mul_inv,
    mul_div_mul_right _ _ (normal_nonzero hξ a)]

theorem label_sum (hξ : IsPrimitiveRoot ξ conductor) (a : ℕ) (i : Fin 29)
    (b : Bool) (k : Label) :
    (∑ z ∈ lags, ξ ^ entryAt (word i b) a k z) =
      individual i b (normU ξ) (normW ξ) (ξ^a) k := by
  unfold lags
  rw [as_lags (normal_fourier hξ), Finset.sum_product]
  simp only [monomial_at hξ, profile, transform, lag, Finset.mul_sum, member]

theorem project_labels {d : ℕ → ZMod m} (hd : admissible d)
    (hξ : IsPrimitiveRoot ξ conductor)
    (he : (∑ k ∈ S, individual i b (normU ξ) (normW ξ) (ξ^a) k) = (q : ℂ)) :
    (∑ k ∈ S, col d (word i b) a k) = (q : ZMod m) * d 0 := by
  let z := fun k : Label × (Label × Label) => entryAt (word i b) a k.1 k.2
  have h : (∑ w ∈ S ×ˢ lags, ξ ^ z w) = (q : ℂ) := by
    rw [Finset.sum_product]
    simp only [z, label_sum hξ, he]
  have g := project hd hξ h
  rw [Finset.sum_product] at g
  exact g

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
