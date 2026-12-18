module

public import ConductorDescent.NineMotion.Middle.Combined

/-!
# Reading the weighted and time coordinates of a matched target
-/

public section

namespace ConductorDescent.NineMotion.Middle.Pairs

open Lanes Pentagon.Binary

/-- All weighted sums, with no time coordinates. -/
@[expose] def low (m : ℕ) : ℕ := piece m 0 (28*22)

/-- The time coordinates with the size of the third mask. -/
@[expose] def high (m : ℕ) : ℕ := m >>> (28*22)

/-- The kth weighted coordinate of the target, stored in 22 bits. -/
@[expose] def cap (m k : ℕ) := piece (low m) (k*22) 22

variable {i r k : ℕ} {d : Site} {T U V : Mask}

private theorem join_nat {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n k c : ℕ) :
    (x+2^n*(y+2^k*c)).toNat = x.toNat+2^n*(y.toNat+2^k*c) := by
  suffices h : x+2^n*(y+2^k*(c:ℤ)) = (↑(x.toNat+2^n*(y.toNat+2^k*c) : ℕ) : ℤ) by
    rw [h,Int.toNat_natCast]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.toNat_of_nonneg hx,
    Int.toNat_of_nonneg hy]

theorem divide {n x : ℕ} (hx : x < 2^n) (y : ℕ) : (x + 2^n * y) >>> n = y := by
  rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hx,Nat.zero_add]

namespace Match

variable (h : Match i r d T U V)
include h

theorem spec_fit : fits 28 22 (spectrum r d) := by
  intro k hk
  have hb := h.limits (frequency_ne hk)
  unfold spectrum
  omega

theorem time_fit : fits 29 6 (signal r d) := fun _ _ => h.pooled_range _

private theorem combined : target r d.val U.card =
    (word 28 22 (spectrum r d)).toNat + 2^(28*22) *
      ((word 29 6 (signal r d)).toNat + 2^174 * U.card) := by
  rw [target_eq,ZMod.natCast_zmod_val]
  exact join_nat (natural h.spec_fit) (natural h.time_fit) _ _ _

theorem read_low :
    low (target r d.val U.card) = (word 28 22 (spectrum r d)).toNat := by
  rw [low,h.combined]
  exact first_field (short (by decide) h.spec_fit) _

theorem read_high : high (target r d.val U.card) =
    (word 29 6 (signal r d)).toNat + 2^174 * U.card := by
  rw [high,h.combined]
  exact divide (short (by decide) h.spec_fit) _

theorem read_cap (hk : k < 28) :
    cap (target r d.val U.card) k = (spectrum r d k).toNat := by
  rw [cap,h.read_low]
  exact Lanes.read h.spec_fit (by decide) hk

end Match

end ConductorDescent.NineMotion.Middle.Pairs
