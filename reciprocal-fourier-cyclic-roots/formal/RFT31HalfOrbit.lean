module

import RFT31CircleOrder
public import RFT31HalfRaise

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {S : Finset Label} {u ω t c : ℂ} {r d p : ℕ}
variable {v : ℕ → ℂ} {x : Label → ℂ} {k h : Label}

/-- Trial exponent one plus thirty times the index. -/
abbrev expn (j : ℕ) := 1 + 30*j

/-- Trial indices zero through twelve except three. -/
abbrev trials := (Finset.range 13).erase 3

/-- All trial roots yield the specified masked transform sum. -/
abbrev tests (ω : ℂ) (S : Finset Label) (x : Label → ℂ) (r : ℕ) (c : ℂ) :=
  ∀ j ∈ trials, obs (ω ^ expn j) S x = 26 * (r : ℂ) * c

theorem available (j : ℕ) (hj : j ∈ trials) : (expn j).Coprime 390 := by
  have hs : ∀ a : Fin 13, a.val ≠ 3 → (expn a.val).Coprime 390 := by decide
  obtain ⟨hn, hr⟩ := Finset.mem_erase.mp hj
  exact hs ⟨j, Finset.mem_range.mp hr⟩ hn

theorem stable {y : ℂ} (h : y^30 = 1) (j : ℕ) : y ^ expn j = y := by
  rw [expn, pow_add, pow_one, pow_mul, h, one_pow, mul_one]

theorem orbit (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (hv : ∀ j, v j ^ 30 = 1)
    (he : obs ω S (batch p u v d) = 26 * (r : ℂ) * (d : ℂ)) :
    tests ω S (batch p u v d) r d := by
  intro j hj
  have h := fixed_batch (v := v) (by decide : 0 < 390)
    (enlarged hu.pow_eq_one (by decide : 3 ∣ 390))
    (enlarged hw.pow_eq_one (by decide : 26 ∣ 390))
    (fun i => enlarged (hv i) (by decide : 30 ∣ 390)) (available j hj) he
  have hc := stable (enlarged hu.pow_eq_one (by decide : 3 ∣ 30)) j
  have hv' : (fun i => v i ^ expn j) = v := funext fun i => stable (hv i) j
  rw [hc, hv'] at h
  exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
