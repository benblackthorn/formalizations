module

public import RFT31GraphDual

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle

open CongruenceTorus

/-- Coefficients indexed by 0,…,b−1 after multiplying by t^r. -/
@[expose] def band (b r : ℕ) [NeZero b] (f : ℂ → ℂ) : Prop :=
  ∃ c : ZMod b → ℂ, ∀ t : ℂ, t ≠ 0 → (∑ i, t ^ i.val * c i) = t ^ r * f t

variable {b r : ℕ} [NeZero b] {f g : ℂ → ℂ} {t : ℂ}

theorem one_term {e : ℕ} (he : e < b) (c : ℂ)
    (h : ∀ t : ℂ, t ≠ 0 → t ^ r * f t = t ^ e * c) : band b r f := by
  refine ⟨fun i => if i = (e : ZMod b) then c else 0, fun t ht => ?_⟩
  rw [h t ht]
  simp [mul_ite, ZMod.val_natCast_of_lt he]

theorem constant (hr : r < b) (c : ℂ) : band b r (fun _ => c) :=
  one_term hr c (fun _ _ => rfl)

theorem interpolate (hf : band b r f) (hg : band b r g)
    (he : ∀ z : ℂ, z ^ b = 1 → f z = g z) (ht : t ≠ 0) : f t = g t := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ b :=
    ⟨_, Complex.isPrimitiveRoot_exp b (NeZero.ne b)⟩
  have hcd : c = d := by
    apply transform_injective hζ
    funext k
    have hu := pow_ne_zero k.val (hζ.ne_zero (NeZero.ne b))
    have hp : (ζ ^ k.val) ^ b = 1 := by rw [pow_flip, hζ.pow_eq_one, one_pow]
    unfold transform character
    rw [hc _ hu, hd _ hu, he _ hp]
  apply mul_left_cancel₀ (pow_ne_zero r ht)
  rw [← hc t ht, ← hd t ht, hcd]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
