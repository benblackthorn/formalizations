module

public import RFT31LastInteger

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

variable {ι : Type} {s : Finset ι} {x : ι → ℕ} {q : ℤ} {ξ : ℂ}

variable {m : ℕ}

theorem translated_atom (n a : ℕ) (ha : a < conductor) :
    conductor ∣ n + (conductor-a) ↔ a = n % conductor := by
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold conductor at *
  omega

theorem reproduce (e : ℕ → ZMod m) (hp : ∀ n, e (n % conductor) = e n) (n : ℕ) :
    (∑ a ∈ Finset.range conductor, e a * (atom (n+(conductor-a)) : ZMod m)) = e n := by
  rw [Finset.sum_eq_single_of_mem (n % conductor) (Finset.mem_range.mpr
    (Nat.mod_lt n (by decide : 0 < conductor)))]
  · have ht := (translated_atom n _ (Nat.mod_lt n (by decide : 0 < conductor))).mpr rfl
    rw [atom, ite_eq_left ht, Int.cast_one, mul_one, hp]
  · intro a ha h
    rw [atom, ite_eq_right (mt (translated_atom n a (Finset.mem_range.mp ha)).mp h),
      Int.cast_zero, mul_zero]

theorem reproduce_diff (e : ℕ → ZMod m) (hp : ∀ n, e (n % conductor) = e n)
    (L : List ℕ) (n : ℕ) :
    (∑ a ∈ Finset.range conductor, e a * ((diff atom L (n+(conductor-a)) : ℤ) : ZMod m)) =
      diff e L n := by
  induction L generalizing n with
  | nil => exact reproduce e hp n
  | cons b L ih =>
    have hr (a : ℕ) : n+(conductor-a)+b = n+b+(conductor-a) := by omega
    simp only [diff, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, hr, ih]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
