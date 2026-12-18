module

public import ConductorDescent.Interval.Small.Eight.Rich
import ConductorDescent.Interval.TriangleNinth

/-!
# The carry in a ninth-root quotient
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


/-- Units digit of the ninth-root exponent in base three. -/
@[expose]
def low (e : Fin 9) : Fin 3 := ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩

/-- High base-three digit of the ninth-root exponent, read modulo three. -/
@[expose]
def high (e : Fin 9) : ZMod 3 := (e.val / 3 : ℕ)

/-- Interpret the units digit as a residue modulo three. -/
@[expose]
def digit (i : Fin 3) : ZMod 3 := i.val

theorem digit_zero : ∑ i, digit i = 0 := by rw [Fin.sum_univ_three]; decide

theorem digit_value (e : Fin 9) :
    probe (root 9) digit (root 9 ^ e.val) = if low e = 1 then high e else 0 := by
  have p := root_primitive 9 (by decide)
  have q := root_primitive 3 (by decide)
  by_cases h : low e = 1
  · let i : Fin 3 := ⟨e.val / 3,by omega⟩
    have eq : root 9 ^ e.val = root 9 * root 3 ^ i.val := by
      rw [← Triangles.root_cube,← pow_mul,← pow_succ']
      apply congrArg ((root 9) ^ ·)
      have r := congrArg Fin.val h
      change e.val % 3 = 1 at r
      change e.val = 3 * (e.val / 3) + 1
      omega
    rw [eq,at_phase (p.ne_zero (by decide)),ite_eq_left h]
    rfl
  have off : (root 9 ^ e.val) ^ 3 ≠ root 9 ^ 3 := by
    rw [Triangles.by_exponent,Triangles.root_cube]
    exact fun he => h (Fin.ext (q.pow_inj (low e).isLt (by decide : 1 < 3)
      (he.trans (pow_one _).symm)))
  rw [off_phase off,ite_eq_right h]

theorem carry (i j : Fin 9) :
    probe (root 9) digit (root 9 ^ i.val / root 9 ^ j.val) =
      if low i = low j + 1 then
        (high i - if low i = 0 then 1 else 0) - high j else 0 := by
  rw [Triangles.quotient,digit_value]
  exact (by decide : ∀ a b, (if low (a-b) = 1 then high (a-b) else 0) =
    if low a = low b + 1 then (high a - if low a = 0 then 1 else 0) - high b else 0) i j

end ConductorDescent.Interval.Small.EightSites
