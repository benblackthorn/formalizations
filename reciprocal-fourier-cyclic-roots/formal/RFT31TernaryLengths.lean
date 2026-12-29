module

public import RFT31AmplitudeNegative

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower

variable {n : ℕ} [NeZero n] {ω : ℂ} {A B x : ZMod n → ℂ}

open Amplitude

theorem residue_at_lag {s : ℕ} {ρ : ℂ} (hρ : IsPrimitiveRoot ρ (3 ^ (s+1)))
    (ha : fixedOrder A (3 ^ (s+1))) (h : ZMod n) :
    cut ρ (ρ - 1) (lag A h - (n : ℂ)) := by
  apply ordinary_residue (v := fun j => A (j+h) / A j) hρ
  refine ⟨ha.1, ?_⟩
  intro j
  rw [div_pow, ha.2, ha.2, div_one]

theorem admissible (hn : 1 < n) (ha : fixedOrder A 3) (hb : fixedOrder B 3)
    (hm : mating A B) : n % 3 = 2 := by
  let ρ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hu : IsPrimitiveRoot ρ (3 ^ (0+1)) :=
    Complex.isPrimitiveRoot_exp 3 (by decide)
  have hi : (1 : ZMod n) ≠ 0 := by
    intro h
    have he : (1 : ZMod n).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn]
    rw [h, ZMod.val_zero] at he
    exact Nat.zero_ne_one he
  have hr : cut ρ (ρ - 1) (((2*((n : ℤ)+1)) : ℤ) : ℂ) := by
    rw [show (((2*((n : ℤ)+1)) : ℤ) : ℂ) =
        -((lag A 1 - n) + (lag B 1 - n)) by
      have hh := hm 1 hi
      rw [show lag B 1 = -2 - lag A 1 from
        eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hh)]
      norm_num; ring]
    exact ((residue_at_lag hu ha 1).add (residue_at_lag hu hb 1)).neg
  have h3 := reduce_int hu hr
  rw [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_ofNat] at h3
  have h : (n : ZMod 3) = 2 :=
    (by decide : ∀ k : ZMod 3, 2 * (k+1) = 0 → k = 2) _ h3
  have := congrArg ZMod.val h
  simpa only [ZMod.val_natCast, show (2 : ZMod 3).val = 2 by decide] using this

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
