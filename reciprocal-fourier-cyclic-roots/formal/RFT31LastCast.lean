module

public import RFT31LastPacked

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

variable {m n : ℕ}

theorem small (hm : 0 < m) (e : ℕ) (L : List ℕ) (n : ℕ) :
    raw m e L n < m := by
  cases L <;> exact Nat.mod_lt _ hm

theorem exact_raw (hm : 0 < m) (e : ℕ) (L : List ℕ) (n : ℕ) :
    (raw m e L n : ZMod m) = diff (read m e) L n := by
  induction L generalizing n with
  | nil => rfl
  | cons a L ih =>
    have h : raw m e L n ≤ raw m e L (n+a)+m :=
      (small hm e L n).le.trans (Nat.le_add_left _ _)
    rw [raw, ZMod.natCast_mod, Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self,
      add_zero, ih (n+a), ih n, diff]

theorem periodic_raw (m e : ℕ) (L : List ℕ) (n : ℕ) :
    raw m e L (n % conductor) = raw m e L n := by
  induction L generalizing n with
  | nil => simp [raw, digit]
  | cons a L ih =>
    have hh : raw m e L (n % conductor + a) = raw m e L (n+a) := by
      rw [← ih (n % conductor + a), Nat.mod_add_mod, ih (n+a)]
    simp only [raw, hh, ih n]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
