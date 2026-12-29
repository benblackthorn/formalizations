module

public import Cyc22EraseFourDyads

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound

/-- Complex cast of a quadratic character matrix entry. -/
@[expose] def Q (h i : Key) := (entry h i : ℂ)

/-- Restriction of a complex number to the two real signs. -/
@[expose] def Pol (a : ℂ) : Prop := a = 1 ∨ a = -1

/-- Coincidence of the last two entries with a distinct first entry. -/
@[expose] def Solo (a b d : ℂ) : Prop := b = d ∧ a ≠ b

theorem Q_read (h a b : Key) : Q h a = Q h b ↔ entry h a = entry h b := by
  simp [Q]

theorem Q_zero (c : Key) : Q c c = 0 := by simp [Q, entry, chi]

theorem Q_bit {h i : Key} (n : h ≠ i) : Pol (Q h i) := by
  have binary : ∀ x y : Key, x ≠ y → entry x y = 1 ∨ entry x y = -1 := by decide
  rcases binary _ _ n with e | e
  · exact Or.inl (by simp [Q, e])
  · exact Or.inr (by simp [Q, e])

variable {A B C D u x y z : ℂ}

theorem polar_ne (p : Pol A) : A ≠ 0 := by
  rcases p with rfl | rfl <;> norm_num

theorem pieces (b : Pol B) (c : Pol C) (d : Pol D) :
    (B = C ∧ B = D) ∨ Solo B C D ∨ Solo C D B ∨ Solo D B C := by
  rcases b with rfl | rfl <;> rcases c with rfl | rfl <;> rcases d with rfl | rfl <;>
    norm_num [Solo]

theorem polar_cover (a : Pol A) (b : Pol B) (c : Pol C) (h : B ≠ C) :
    A = B ∨ A = C := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> rcases c with rfl | rfl <;>
    norm_num at h
  all_goals norm_num

theorem split_row (a : Pol A) (b : Pol B) (c : Pol C)
    (h : Solo B C D) (mass : u+x+y+z = 0) (row : A*u+B*x+C*y+D*z = 0) :
    x = 0 ∨ u+x = 0 := by
  have nz := sub_ne_zero.mpr h.2
  rcases polar_cover a b c h.2 with ab | ac
  · right
    refine (mul_eq_zero.mp (show (B-C)*(u+x) = 0 from ?_)).resolve_left nz
    calc
      _ = (A*u+B*x+C*y+D*z) - C*(u+x+y+z) := by rw [ab, ← h.1]; ring
      _ = _ := by rw [row, mass, mul_zero, sub_self]
  · left
    refine (mul_eq_zero.mp (show (B-C)*x = 0 from ?_)).resolve_left nz
    calc
      _ = (A*u+B*x+C*y+D*z) - C*(u+x+y+z) := by rw [ac, ← h.1]; ring
      _ = _ := by rw [row, mass, mul_zero, sub_self]

theorem centered (b : Pol B) (c : Pol C) (h : Solo B C D)
    (mass : u+x+y+z = 0) (row : B*x+C*y+D*z = 0) : u = -2*x := by
  have opposite : B = -C := by
    have n := h.2
    rcases b with rfl | rfl <;> rcases c with rfl | rfl <;> norm_num at n
    all_goals norm_num
  have eq : C*(u+2*x) = 0 := by
    calc
      _ = C*(u+x+y+z) - (B*x+C*y+D*z) := by rw [opposite, ← h.1]; ring
      _ = _ := by rw [mass, row, mul_zero, sub_self]
  have e := (mul_eq_zero.mp eq).resolve_left (polar_ne c)
  calc
    _ = (u+2*x) - 2*x := by ring
    _ = _ := by rw [e]; ring

theorem three_bits (a : Pol A) (b : Pol B) (d : Pol D)
    (h : -2*A+B+D = 0) : A = B ∧ A = D := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> rcases d with rfl | rfl <;>
    norm_num at h
  all_goals norm_num

theorem four_bits (a : Pol A) (b : Pol B) (c : Pol C) (d : Pol D)
    (h : -2*A+B+2*C-D = 0) : A = C ∧ B = D := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> rcases c with rfl | rfl <;>
    rcases d with rfl | rfl <;> norm_num at h
  all_goals norm_num

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Recover
end
