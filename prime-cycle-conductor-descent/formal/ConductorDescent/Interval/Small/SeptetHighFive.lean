module

public import ConductorDescent.Interval.Small.SeptetLabels

/-!
# A displaced pentagon
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {a b c d u v w z : ℂ}


theorem caught (hk : 0 < k) (hc : c ∈ roots k) (hd : d ∈ roots k)
    (hit : 3 ≤ powerCount 3 1 X) (tm : 3 ∣ m)
    (eq : X = cycleBag 3 a + cycleBag 3 b + (cycleBag 5 c + cycleBag 5 d))
    (prod : a ^ m * b ^ m = 1) : a ^ m = 1 ∧ b ^ m = 1 := by
  have l := powerCount_other hk.ne' (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
    (by decide) 1 hc
  have r := powerCount_other hk.ne' (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
    (by decide) 1 hd
  have base {x : ℂ} (h : x ^ 3 = 1) : x ^ m = 1 := by
    obtain ⟨v, rfl⟩ := tm
    rw [pow_mul, h, one_pow]
  rw [eq] at hit
  simp only [powerCount_add, count_full (by decide : Nat.Prime 3) (dvd_refl 3)] at hit
  have some : a ^ 3 = 1 ∨ b ^ 3 = 1 := by
    split_ifs at hit <;> first | omega | tauto
  rcases some.imp base base with h|h <;> simp [h] at prod ⊢ <;> assumption

theorem both_move (tm : 3 ∣ m) (fm : 5 ∣ m)
    (eq : X = cycleBag 3 a + cycleBag 3 b + (cycleBag 5 c + cycleBag 5 d))
    (am : a ^ m = 1) (bm : b ^ m = 1) (move : Moving m X) : c ^ m ≠ 1 ∧ d ^ m ≠ 1 := by
  have only (z : ℂ) (hz : z ∈ X) (nz : z ^ m ≠ 1) : z ^ m = c ^ m ∨ z ^ m = d ^ m := by
    rw [eq] at hz
    simp only [Multiset.mem_add] at hz
    rcases hz with (w|w)|(w|w)
    · exact (nz ((constant (by decide) tm w).trans am)).elim
    · exact (nz ((constant (by decide) tm w).trans bm)).elim
    · exact .inl (constant (by decide) fm w)
    exact .inr (constant (by decide) fm w)
  obtain ⟨x, hx, y, hy, nx, ny, diff⟩ := move
  rcases only x hx nx with l | l <;> rcases only y hy ny with r | r <;>
    grind only

theorem fifth_few (hk : 0 < k) (ha : a ∈ roots k) (hb : b ∈ roots k) (fm : 5 ∣ m)
    (eq : X = cycleBag 3 a + cycleBag 3 b + (cycleBag 5 c + cycleBag 5 d))
    (cm : c ^ m ≠ 1) (dm : d ^ m ≠ 1) : powerCount 5 1 X ≤ 2 := by
  have l := powerCount_other hk.ne' (by decide : Nat.Prime 5) (by decide : Nat.Prime 3)
    (by decide) 1 ha
  have r := powerCount_other hk.ne' (by decide : Nat.Prime 5) (by decide : Nat.Prime 3)
    (by decide) 1 hb
  have base {x : ℂ} (h : x ^ 5 = 1) : x ^ m = 1 := by
    obtain ⟨v, rfl⟩ := fm
    rw [pow_mul, h, one_pow]
  rw [eq]
  simp only [powerCount_add, count_full (by decide : Nat.Prime 5) (dvd_refl 5),
    ite_eq_right (mt base cm), ite_eq_right (mt base dm)]
  omega

end ConductorDescent.Interval.Small.Septet
