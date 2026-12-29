module

public import RFT31LastColumns
import Mathlib.Data.Nat.ModEq

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

variable {d e p a c k f g r : ℕ}

theorem reduced (hr : r ∣ conductor) (hp : periodTest d r = true) (n : ℕ) :
    read 8 d n = read 8 d (n%r) := by
  unfold periodTest at hp
  have hh := beq_iff_eq.mp (scan_at hp (Nat.mod_lt n (by decide : 0 < conductor)))
  change digit 8 d (n % conductor) = digit 8 d (n % conductor % r) at hh
  rw [Nat.mod_mod_of_dvd n hr] at hh
  have h : digit 8 d (n % conductor) = digit 8 d n := by simp [digit]
  rw [h] at hh
  exact congrArg (fun y : ℕ => (y : ZMod 8)) hh

theorem certify (e : ℕ) (hr : r ∣ conductor) (h0 : read 8 d 0 = 4)
    (hp : periodTest d r = true) (hc : check 8 d e = true) : ready d r := by
  refine ⟨checked (by decide) hc,h0,hr,?_⟩
  intro x y he
  rw [reduced hr hp x, reduced hr hp y]
  exact congrArg (read 8 d) he

theorem key_congr (hr : r ∣ conductor) (ha : a ≡ c [MOD r]) (p j : ℕ) :
    key p a j ≡ key p c j [MOD r] := by
  unfold key Nat.ModEq
  rw [Nat.mod_mod_of_dvd _ hr, Nat.mod_mod_of_dvd _ hr]
  exact (ha.mul_right _).add_left _

theorem entry_congr (hr : r ∣ conductor) (ha : a ≡ c [MOD r])
    {k l : ℕ} (hk : 690*k ≡ 690*l [MOD r]) (p h j : ℕ) :
    entry p a k h j ≡ entry p c l h j [MOD r] := by
  have hn (y : ℕ) : key p y j ≤ conductor :=
    (Nat.mod_lt _ (by decide : 0 < conductor)).le
  refine ((hk.mul_right h).add (key_congr hr ha p _)).add ?_
  apply (key_congr hr ha p j).add_left_cancel
  rw [Nat.add_sub_of_le (hn a), Nat.add_sub_of_le (hn c)]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
