module

public import ConductorDescent.Census24.Multisets

/-!
# The first three columns

Their sum is the full content. The five copies of digit one allow
a cyclic rotation placing a maximal count first and a strictly
smaller count last.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- The fixed content in packed form. -/
@[expose]
def content : ℕ := 0x55554

/-- The orientation for the first three columns. -/
@[expose]
def Initial (w : Word) : Prop :=
  bin 3 w 1 1 ≤ bin 3 w 0 1 ∧ bin 3 w 2 1 < bin 3 w 0 1

variable {w : Word}

theorem thirds (w : Word) (d : ZMod 5) :
    bin 3 w 0 d + bin 3 w 1 d + bin 3 w 2 d = count w d := by
  simp only [bin, count, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have ht := Nat.mod_lt x.val (by decide : 0 < 3)
  rcases (show x.val%3 = 0 ∨ x.val%3 = 1 ∨ x.val%3 = 2 by omega) with h | h | h <;>
    simp [h]

theorem five_ones (hb : Balanced w) :
    bin 3 w 0 1 + bin 3 w 1 1 + bin 3 w 2 1 = 5 := by
  rw [thirds]
  simpa only [ite_eq_right (by decide : (1 : ZMod 5) ≠ 0), Nat.add_zero] using hb 1

theorem pack_content (hb : Balanced w) : pack (fun i => count w i) = content := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have h4 := hb 4
  simp only [show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide,
    show (3 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 0 by decide,
    ite_false, ite_true] at h0 h1 h2 h3 h4
  change count w 0 + 16 * (count w 1 + 16 * (count w 2 +
    16 * (count w 3 + 16 * count w 4))) = 349524
  omega

theorem three_columns (hb : Balanced w) :
    column 3 w 0 + column 3 w 1 + column 3 w 2 = content := by
  rw [column, column, column, ← pack_add, ← pack_add, ← pack_content hb]
  exact pack_congr (fun i _ => thirds w i)

theorem rotate_thirds (hb : Balanced w) : ∃ i : ℕ, i < 3 ∧ Initial (shift ↑(1*i) w) := by
  have turn (k : ℕ) : Initial (shift ↑(1*k) w) ↔
      bin 3 w ((1+1*k)%3) 1 ≤ bin 3 w ((0+1*k)%3) 1 ∧
      bin 3 w ((2+1*k)%3) 1 < bin 3 w ((0+1*k)%3) 1 := by
    have eq := @bin_shift 3
    simp only [Initial, @eq 0 (by decide) (by decide), @eq 1 (by decide) (by decide),
      @eq 2 (by decide) (by decide)]
  have hh := five_ones hb
  rcases (show (bin 3 w 1 1 ≤ bin 3 w 0 1 ∧ bin 3 w 2 1 < bin 3 w 0 1) ∨
      (bin 3 w 2 1 ≤ bin 3 w 1 1 ∧ bin 3 w 0 1 < bin 3 w 1 1) ∨
      (bin 3 w 0 1 ≤ bin 3 w 2 1 ∧ bin 3 w 1 1 < bin 3 w 2 1) by omega)
      with h | h | h
  · exact ⟨0,by decide,(turn 0).mpr h⟩
  · exact ⟨1,by decide,(turn 1).mpr h⟩
  exact ⟨2,by decide,(turn 2).mpr h⟩

end ConductorDescent.Census24
