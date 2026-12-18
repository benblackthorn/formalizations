module

public import ConductorDescent.Interval.Small.SeptetDirected

/-!
# The two triangle phases are fifteenth roots
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


variable {a b z w : ℂ}

private theorem distinguish (hit : a = z ∨ b = z)
    (same : (if a = z then 3 else 0) + (if b = z then 9 else 0) =
      (if a = w then 3 else 0) + (if b = w then 9 else 0)) : z = w := by
  split_ifs at same <;> first | omega | grind only

private theorem odd_inv (ho : Odd k) (hz : z ^ k = 1) (e : z = z⁻¹) : z = 1 := by
  have nz : z ≠ 0 := letter_ne_zero ho.pos.ne' hz
  have sq : z ^ 2 = 1 := by
    rw [sq]
    exact (congrArg (z * ·) e).trans (mul_inv_cancel₀ nz)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr ho)
    (orderOf_dvd_of_pow_eq_one sq) (orderOf_dvd_of_pow_eq_one hz))

private theorem fixed (ko : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (eq : rowBag A = {1} + (cycleBag 3 a + cycleBag 3 b))
    (na : a ^ (3*r) ≠ 1) (ap : (a ^ (3*r)) ^ 5 = 1) (bm : b ^ (3*r) = 1)
    (off : Twelve (3*r) A B) (reflect : Reflected r A B) (hz : z ^ r = a ^ (3*r))
    (legal : z ^ k = 1) (hit : a ^ 3 = z ∨ a ^ 3 / b ^ 3 = z) : z ^ 5 = 1 := by
  have nz := letter_ne_zero ko.pos.ne' legal
  obtain ⟨w, hw, flip, same⟩ := reflect z nz (by rwa [hz]) (by rwa [hz])
  rw [split_count ko.pos ha hb eq na ap bm off hz,
    split_count ko.pos ha hb eq na ap bm off (hw.trans hz)] at same
  have zw := distinguish hit same
  rw [← zw] at flip
  exact odd_inv ko (by rw [pow_right_comm, legal, one_pow]) flip

theorem fifteen (ko : Odd k) (pow : ∀ x, (A x ^ (3 * r)) ^ 5 = 1)
    (h : Split k (3*r) A) (off : Twelve (3*r) A B) (reflect : Reflected r A B) :
    ∃ a ∈ roots k, ∃ b ∈ roots k, (a ^ 3) ^ 5 = 1 ∧ (b ^ 3) ^ 5 = 1 ∧
      rowBag A = {1} + (cycleBag 3 a + cycleBag 3 b) := by
  obtain ⟨a,ha,b,hb,na,bm,eq⟩ := h
  have ap := phase pow eq
  have af : (a ^ 3) ^ 5 = 1 :=
    fixed ko ha hb eq na ap bm off reflect (pow_mul a 3 r).symm (letter_pow ha) (.inl rfl)
  have ratio : (a ^ 3 / b ^ 3) ^ 5 = 1 := fixed ko ha hb eq na ap bm off reflect
    (by rw [div_pow, ← pow_mul, ← pow_mul, bm, div_one])
    (by rw [div_pow, letter_pow (j := 3) ha, letter_pow (j := 3) hb, div_one]) (.inr rfl)
  rw [div_pow, af, one_div, inv_eq_one] at ratio
  exact ⟨a,ha,b,hb,af,ratio,eq⟩

end ConductorDescent.Interval.Small.Septet
