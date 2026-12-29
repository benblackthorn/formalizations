module

public import BHCatalogueExpansion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Each input lies in the signed 17-bit range. Taking a difference,
combining the two slots with multipliers of magnitude at most two and
summing over eight columns keeps the magnitude at most 2^22. -/

public section

namespace BHCatalogue.Packing

private theorem part_bound (x : ℕ) : |part x| ≤ 65536 := by
  have mod := Nat.mod_lt x (show 0 < 131072 by decide)
  rw [abs_le]
  unfold part
  split <;> omega

/-- Both stored components lie in the signed 17-bit range. -/
theorem digit_bound (b : Blocks) (i j : I) (u : J) : Box 65536 (digit b i j u) :=
  ⟨part_bound _, part_bound _⟩

/-- Enlarge a box without changing the entries. -/
theorem Box.mono {n m : ℤ} {x : Code} (h : Box n x) (le : n ≤ m) : Box m x :=
  ⟨h.1.trans le, h.2.trans le⟩

private theorem difference {x y : Code} (hx : Box 65536 x) (hy : Box 65536 y) :
    Box 131072 (x - y) := by
  simp only [Box, Prod.fst_sub, Prod.snd_sub, abs_le] at *
  omega

private theorem pair {a b c d : ℤ} (ha : |a| ≤ 2) (hb : |b| ≤ 131072)
    (hc : |c| ≤ 2) (hd : |d| ≤ 131072) : |a * b + c * d| ≤ 524288 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hb (abs_nonneg _) (by decide))
    (mul_le_mul hc hd (abs_nonneg _) (by decide))

private theorem small_coeff : ∀ (real : Bool) (t : Fin 4) (z : ZMod 8),
    let c := coeff real t z
    |c.1| ≤ 2 ∧ |c.2| ≤ 2 ∧ |(if real then 2 else 0) * c.2| ≤ 2 := by
  decide

private theorem small_term (real : Bool) (t : Fin 4) (z : ZMod 8) (x : Code)
    (hx : Box 131072 x) : Box 524288 (term real (coeff real t z) x) := by
  obtain ⟨a, b, c⟩ := small_coeff real t z
  exact ⟨pair a hx.1 c hx.2, pair a hx.2 b hx.1⟩

private theorem eight (f : I → ℤ) (small : ∀ j, |f j| ≤ 524288) :
    |∑ j, f j| ≤ 4194304 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have bound := Finset.univ.sum_le_card_nsmul (fun j => |f j|) 524288 (fun j _ => small j)
  rw [Finset.card_univ, Fintype.card_fin] at bound
  exact bound

/-- Neither component of a test result reaches the radix, even after
subtracting a second result of the same size. -/
theorem row_bound (real : Bool) (e : Board) (b : Blocks) (i k : I) (t : Fin 4) (u : J) :
    Box 4194304 (digitRow real e b i k t u) := by
  have h (j : I) := small_term real t (e i j - e k j) _
    (difference (digit_bound b i j u) (digit_bound b k j u))
  simp only [Box, digitRow, Prod.fst_sum, Prod.snd_sum]
  exact ⟨eight _ (fun j => (h j).1), eight _ (fun j => (h j).2)⟩

end BHCatalogue.Packing
