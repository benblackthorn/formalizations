module

public import RFT31HalfQuarter
public import RFT31HalfTransfer

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t ω : ℂ} {i : Fin 29} {b : Bool} {p m r : ℕ}

variable {N a d : ℕ} {v : ℕ → ℂ} {S : Finset Label}

theorem monomial [NeZero N] (hu : u^N = 1) (ht : t^N = 1) (hw : ω^N = 1)
    (p a : ℕ) (k h j : Label) :
    follows N a (character ω k h * (shore p u t (j+h) / shore p u t j))
      (character (ω^a) k h *
        (shore p (u^a) (t^a) (j+h) / shore p (u^a) (t^a) j)) := by
  have he (b : ℕ) : character ω k h ^ b = character (ω ^ b) k h := by
    rw [character, character, pow_flip _ h.val b, pow_flip ω k.val b]
  have hv : (character ω k h * (shore p u t (j+h) / shore p u t j)) ^ N = 1 := by
    rw [mul_pow, div_pow, he, hw, shore_order _ hu ht, shore_order _ hu ht,
      character, one_pow, one_pow, div_one, mul_one]
  have hh := follow_root hv a
  rw [mul_pow, div_pow, he, shore_power, shore_power] at hh
  exact hh

theorem natural (hn : 0 < N) (hu : u^N = 1) (hw : ω^N = 1) (hv : ∀ j, v j ^ N = 1)
    (p a d : ℕ) (S : Finset Label) :
    follows N a (obs ω S (batch p u v d))
      (obs (ω^a) S (batch p (u^a) (fun j => v j ^ a) d)) := by
  let : NeZero N := ⟨hn.ne'⟩
  simp only [obs, transform, batch, lag, Finset.mul_sum]
  refine follow_sum S _ _ (fun k _ => follow_sum Finset.univ _ _ (fun h _ => ?_))
  refine follow_sum (Finset.range d) _ _ (fun j _ => ?_)
  exact follow_sum Finset.univ _ _ fun l _ => monomial hu (hv j) hw p a k h l

theorem fixed_batch (hn : 0 < N) (hu : u^N = 1) (hw : ω^N = 1)
    (hv : ∀ j, v j ^ N = 1) (ha : a.Coprime N)
    (he : obs ω S (batch p u v d) = 26 * (r : ℂ) * (d : ℂ)) :
    obs (ω^a) S (batch p (u^a) (fun j => v j ^ a) d) = 26 * (r : ℂ) * (d : ℂ) := by
  have h := follow_value (b := 26*r*d) hn ha (natural hn hu hw hv p a d S)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h (by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using he)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
