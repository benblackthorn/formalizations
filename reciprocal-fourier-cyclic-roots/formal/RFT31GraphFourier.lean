module

public import RFT31GraphStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

variable {n : ℕ} [NeZero n] {ω : ℂ}

theorem periodic {R : Type*} [Monoid R] {s : ℕ} {x : R} (h : x ^ s = 1) (a : ℕ) :
    x ^ (a % s) = x ^ a := by
  have e := congrArg (fun m : ℕ => x ^ m) (Nat.mod_add_div a s)
  simpa only [pow_add, pow_mul, h, one_pow, mul_one] using e

theorem pow_flip {R : Type*} [Monoid R] (x : R) (a b : ℕ) :
    (x ^ a) ^ b = (x ^ b) ^ a := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

omit [NeZero n] in
theorem character_flip (ω : ℂ) (k j : ZMod n) :
    character ω k j = character ω j k :=
  pow_flip ω _ _

theorem character_add (hω : IsPrimitiveRoot ω n) (k i j : ZMod n) :
    character ω k (i + j) = character ω k i * character ω k j := by
  have hp : (ω ^ k.val) ^ n = 1 := by rw [pow_flip, hω.pow_eq_one, one_pow]
  unfold character
  rw [ZMod.val_add, periodic hp, pow_add]

theorem character_total (hω : IsPrimitiveRoot ω n) (h : ZMod n) :
    (∑ k : ZMod n, character ω k h) = if h = 0 then (n : ℂ) else 0 := by
  by_cases he : h = 0
  · subst h
    simp [character, ZMod.card]
  rw [ite_eq_right he]
  have hn : ω ^ h.val ≠ 1 := by
    intro hv
    have hd := Nat.eq_zero_of_dvd_of_lt (hω.dvd_of_pow_eq_one _ hv) h.val_lt
    apply he
    rw [← ZMod.natCast_zmod_val h, hd, Nat.cast_zero]
  have hw : character ω h 1 = ω ^ h.val := by
    rw [character_flip, character, ZMod.val_one_eq_one_mod, periodic hω.pow_eq_one, pow_one]
  let f (k : ZMod n) := character ω k h
  have ht : (∑ k, f k) = (∑ k, f k) * ω ^ h.val := by
    calc
      _ = ∑ k : ZMod n, f (k + 1) := by
        symm
        exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun _ => rfl)
      _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro k _
        unfold f
        rw [character_flip ω (k + 1), character_add hω, hw, character_flip ω h k]
  have hz : (∑ k, f k) * (ω ^ h.val - 1) = 0 := by
    rw [mul_sub, mul_one, ← ht, sub_self]
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn)

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
