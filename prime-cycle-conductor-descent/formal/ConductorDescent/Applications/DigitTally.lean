module

public import ConductorDescent.Applications.DigitScore

/-!
# Counting free columns

When the diagonal entry is zero the column contributes one
free coordinate. The masks record the exact running number.
-/

public section

namespace ConductorDescent.DigitCheck

/-- A diagonal entry is nonzero at these positions. -/
@[expose]
def hit (w : ℕ) (P : ℕ → Lanes) (j : ℕ) : ℕ := (get w j (P j)).nz

/-- The number of free columns among the first j is i. -/
@[expose]
def tally (w : ℕ) (P : ℕ → Lanes) : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then mask w else 0
  | j + 1, i => choose (hit w P j) (tally w P j i)
      (if i = 0 then 0 else tally w P j (i - 1))

/-- Number of free entries in an initial segment of the diagonal. -/
@[expose]
def free (w p : ℕ) (P : ℕ → Lanes) (j : ℕ) : ℕ :=
  ((Finset.range j).filter fun i => coeff w p i (P i) = 0).card

variable {w p n j k : ℕ} {P : ℕ → Lanes}

theorem hit_bit :
    (hit w P j).testBit p = true ↔ coeff w p j (P j) ≠ 0 := by
  rw [hit, at_nonzero, at_get]

theorem free_step :
    free w p P (j + 1) = free w p P j + if coeff w p j (P j) = 0 then 1 else 0 := by
  rw [free, free, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

theorem choose_bit (a x y p : ℕ) :
    (choose a x y).testBit p = if a.testBit p then x.testBit p else y.testBit p := by
  simp only [choose, ← NatOps.bxor, ← NatOps.band]
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
  exact (by decide : ∀ b x y : Bool, (y ^^ (b && (x ^^ y))) = if b then x else y) _ _ _

theorem tally_bit (hp : p < w) :
    (tally w P j k).testBit p = true ↔ free w p P j = k := by
  induction j generalizing k with
  | zero =>
    rw [tally]
    split
    · subst k
      simp [mask_bit hp, free]
    rename_i h
    simp [free, Ne.symm h]
  | succ j ih =>
    rw [tally, choose_bit, free_step]
    by_cases h : coeff w p j (P j) = 0
    · rw [ite_eq_right (show ¬(hit w P j).testBit p = true by rw [hit_bit]; exact not_not.mpr h),
        ite_eq_left h]
      split
      · subst k
        simp
      rw [ih]
      omega
    rw [ite_eq_left (hit_bit.mpr h), ite_eq_right h, add_zero, ih]

theorem free_mono (hle : j ≤ k) : free w p P j ≤ free w p P k :=
  Finset.card_le_card fun _ hi => Finset.mem_filter.mpr
    ⟨Finset.range_mono hle (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩

theorem free_lt (hj : j < k) (h : coeff w p j (P j) = 0) : free w p P j < free w p P k := by
  have hstep := @free_step w p j P
  rw [ite_eq_left h] at hstep
  exact Nat.le_trans hstep.ge (free_mono hj)

end ConductorDescent.DigitCheck
