module

public import RFT31HalfPrime

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {S : Finset Label} {u ω t c : ℂ} {r d p : ℕ}
variable {v : ℕ → ℂ} {x : Label → ℂ} {k h : Label}

theorem odd_twists (hw : IsPrimitiveRoot ω 26) (hk : ¬(k = 0 ∨ k = 13))
    (x : Label → ℂ) :
    (∑ j ∈ Finset.range 13, transform (ω ^ expn j) x k) =
      13*x 0 + 13*parity k*x 13 := by
  unfold transform
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, rotate_sum hw hk, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib]
  simp

/-- Anchor profile equal to one at zero and 27 elsewhere. -/
noncomputable abbrev axis (k : Label) : ℂ := if k = 0 then 1 else 27
/-- Parity sign set to zero at the two anchor frequencies. -/
noncomputable abbrev tilt (k : Label) : ℂ := if k = 0 ∨ k = 13 then 0 else parity k

/-- Prescribed initial value and transform values at zero and thirteen. -/
abbrev pinned (ω : ℂ) (x : Label → ℂ) (c : ℂ) :=
  x 0 = 26*c ∧ transform ω x 0 = c ∧ transform ω x 13 = 27*c

theorem character_trace (hw : IsPrimitiveRoot ω 26) (hx : pinned ω x c) (k : Label) :
    (∑ j ∈ trials, transform (ω ^ expn j) x k) =
      12*axis k*c + 13*tilt k*(x 13 + c) := by
  have hcard : trials.card = 12 := by decide
  by_cases hk : k = 0 ∨ k = 13
  · rcases hk with h | h
    · subst k
      have he (j : ℕ) : transform (ω ^ expn j) x 0 = c := by
        rw [← hx.2.1]
        simp [transform, character]
      simp [he, axis, tilt, hcard]
    · subst k
      simp [fixed_middle hw, hx.2.2, axis, tilt, hcard, show (13 : Label) ≠ 0 by decide]
     ; ring
  have h0 : k ≠ 0 := fun h => hk (Or.inl h)
  have he := Finset.sum_erase_add (Finset.range 13)
    (fun j => transform (ω ^ expn j) x k) (Finset.mem_range.mpr (by decide : 3 < 13))
  rw [odd_twists hw hk, missed hw, hx.1, hx.2.1, hx.2.2] at he
  rw [axis, tilt, ite_eq_right h0, ite_eq_right hk]
  unfold trials
  unfold parity at he ⊢
  by_cases hj : k.val % 2 = 0 <;> simp only [hj, ite_true, ite_false] at he ⊢
    <;> linear_combination he

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
