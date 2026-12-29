module

public import RFT31RigidLifts

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

open RigidTrace

variable {ξ ω : ℂ} {w : Word}

/-- The same integer-polynomial field generator carries both original roots.
This lift fixes the time root and changes only the ninth root. -/
theorem color_action (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    {m s : ℕ} (hd : m % 9 = s) (ht : m % 26 = 1) :
    Carries (ξ * ω) ((ξ * ω) ^ m) ξ (ξ ^ s) ∧
    Carries (ξ * ω) ((ξ * ω) ^ m) ω ω := by
  let x := ξ * ω
  have recover (r : ℕ) : Carries x (x ^ m) (x ^ r) ((x ^ r) ^ m) := by
    rw [exchange x r m]
    exact (Carries.generator x (x ^ m)).pow r
  have a := recover 208
  have b := recover 27
  have ha : x ^ 208 = ξ := (combined hξ hω).2.1
  have hb : x ^ 27 = ω := (combined hξ hω).2.2
  rw [ha, ← periodic_power hξ.pow_eq_one m, hd] at a
  rw [hb, ← periodic_power hω.pow_eq_one m, ht, pow_one] at b
  exact ⟨a, b⟩

theorem transfer_color (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26)
    (w : Word) (S : Finset Time) (q : ℚ)
    (hq : ∑ k ∈ S, fromLags w ξ ω k = (q : ℂ))
    {m s : ℕ} (hm : m.Coprime 234) (hd : m % 9 = s) (ht : m % 26 = 1) :
    ∑ k ∈ S, fromLags w (ξ ^ s) ω k = (q : ℂ) := by
  obtain ⟨hrow, htime⟩ := color_action hξ hω hd ht
  refine Carries.rational (by decide : 0 < 234) (combined hξ hω).1 hm ?_ q hq
  refine Carries.sum S ?_
  intro k
  unfold fromLags
  refine Carries.sum Finset.univ ?_
  intro h
  refine Carries.mul ?_ ((htime.pow k.val).pow h.val)
  unfold autocorrelation
  exact Carries.sum Finset.univ fun j => hrow.pow (w (j + h) - w j).val

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
