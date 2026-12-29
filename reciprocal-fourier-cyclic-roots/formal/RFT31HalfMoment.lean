module

public import RFT31HalfSeries
import Mathlib.Algebra.BigOperators.Field

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t v ω : ℂ} {m r p : ℕ} {f : ℂ → ℂ}
variable {c : ZMod 5 → ℂ} {i : Fin 29} {b : Bool}

/-- The five coefficients represent the function multiplied by the parameter squared. -/
abbrev represents (f : ℂ → ℂ) (c : ZMod 5 → ℂ) : Prop :=
  ∀ y : ℂ, y ≠ 0 → (∑ j, y^j.val * c j) = y^2 * f y

theorem middle_only (hv : IsPrimitiveRoot v m) (hm : 3 ≤ m) (j : ZMod 5) :
    v^j.val = v^2 ↔ j = 2 := by
  constructor
  · intro he
    have hh : j.val % m = 2 := by
      refine hv.injOn_pow (Finset.mem_range.mpr (Nat.mod_lt _ (by omega : 0 < m)))
        (Finset.mem_range.mpr (by omega : 2 < m)) ?_
      dsimp only
      rw [periodic hv.pow_eq_one, he]
    have hj := j.val_lt
    have h2 : j.val = 2 := by
      by_cases h : j.val < m
      · rwa [Nat.mod_eq_of_lt h] at hh
      have ht : m = 3 ∨ m = 4 := by omega
      rcases ht with h3 | h4
      · rw [h3] at hh
        omega
      · rw [h4] at hh
        omega
    rw [← ZMod.natCast_zmod_val j, h2, Nat.cast_ofNat]
  · rintro rfl
    rfl

theorem at_twist (hc : represents f c) (ht : t ≠ 0) (hv : v ≠ 0) (j : ℕ) :
    t^2 * f (t * v^j) =
      ∑ l : ZMod 5, (v^l.val / v^2)^j * (t^l.val * c l) := by
  have hn := pow_ne_zero j (pow_ne_zero 2 hv)
  calc
    _ = ((t * v^j)^2 * f (t * v^j)) / (v^2)^j := by
      apply (eq_div_iff hn).mpr
      rw [mul_pow, pow_flip v j 2]
      ring
    _ = _ := by
      rw [← hc _ (mul_ne_zero ht (pow_ne_zero j hv)), Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [mul_pow, div_pow, pow_flip v j l.val, div_eq_mul_inv, div_eq_mul_inv]
      ring

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
