module

public import ConductorDescent.Applications.TripleSkew

/-!
# The trial matrix contains every balanced partition

The first twenty-nine equations are diagonal. At every other
row a change of representatives makes the coefficients equal
to the lag differences of the first part.
-/

public section

namespace ConductorDescent.Triples

open DigitCheck

variable {a w p i l : ℕ} {T : Part}

theorem chunk_bit (a : ℕ) (hp : p < w) (i : ℕ) :
    (chunk a w i).testBit p = (seedColumn i).testBit (a + p) := by
  rw [chunk, OddCatalog.small_eq, Nat.testBit_and, Nat.testBit_shiftRight,
    mask_bit hp, Bool.and_true]

theorem chunk_read (a : ℕ) (hp : p < w) : read (chunk a w) p = seed (a + p) := by
  ext x
  rw [mem_read, seed, mem_read, chunk_bit a hp]

theorem chunk_ink (a : ℕ) (hp : p < w) (i : ℕ) :
    (mark (chunk a w (i % 29))).atBit p = ink (seed (a + p)) i := by
  rw [at_mark, chunk_bit a hp, ink, seed]
  simp only [mem_read, ZMod.val_natCast]

theorem chunk_site (a : ℕ) (hp : p < w) (hi : i < 29) :
    (chunk a w i).testBit p = true ↔ (i : ZMod 29) ∈ seed (a + p) := by
  rw [chunk_bit a hp, seed, mem_read, ZMod.val_natCast_of_lt hi]

theorem diagonal (a : ℕ) (hp : p < w) (l i : ℕ) :
    (chunk a w l <<< (w * l)).testBit (i * w + p) =
      if i = l then (chunk a w l).testBit p else false := by
  rw [Nat.testBit_shiftLeft, Nat.mul_comm w l]
  rcases lt_trichotomy i l with h | rfl | h
  · have hh := Nat.mul_le_mul_right w h
    rw [Nat.succ_mul] at hh
    simp [h.ne, show ¬l * w ≤ i * w + p by omega]
  · simp
  have hh := Nat.mul_le_mul_right w h
  rw [Nat.succ_mul] at hh
  simp [h.ne', chunk, OddCatalog.small_eq, DigitCheck.mask,
    show ¬i * w + p - l * w < w by omega]

private theorem first (h : Admits (seed (a + p)) T) (hp : p < w) (hl : l < 29) :
    score w p 29 (equations a w l) (fun i => signed (seed (a + p)) T i) = 0 := by
  rw [score]
  apply Finset.sum_eq_zero
  intro i _
  rw [equations, ite_eq_left hl, coeff, at_mark, diagonal a hp]
  by_cases hi : i = l
  · subst i
    rw [ite_eq_left rfl, h.sign]
    by_cases hx : (l : ZMod 29) ∈ seed (a + p)
    · rw [ite_eq_left hx, mul_zero]
    rw [ite_eq_right (mt (chunk_site a hp hl).mp hx), zero_mul]
  simp [hi]

theorem Admits.solve (h : Admits (seed (a + p)) T) (hp : p < w) :
    Satisfies w p 29 43 (equations a w) (fun i => signed (seed (a + p)) T i) := by
  intro l hl
  by_cases h₁ : l < 29
  · exact first h hp h₁
  let t := l - 29 + 1
  rw [score, OddCatalog.sum_sites]
  apply Eq.trans _ (h.linear (t : ZMod 29))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [equations, ite_eq_right h₁, coeff_collect hp i.val_lt, at_diff,
    chunk_ink a hp, chunk_ink a hp]
  have ht : t ≤ 29 + i.val := by unfold t; omega
  change (ink _ (↑(i.val + t : ℕ)) - ink _ (↑(29 + i.val - t : ℕ))) * _ = _
  rw [Nat.cast_sub ht, Nat.cast_add i.val t, Nat.cast_add 29 i.val,
    ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val, sub_eq_add_neg i]

end ConductorDescent.Triples
