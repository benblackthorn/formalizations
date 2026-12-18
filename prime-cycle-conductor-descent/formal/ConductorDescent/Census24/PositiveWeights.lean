module

public import ConductorDescent.Census24.PositiveArithmetic

/-!
# Coefficients of the two signed sums

The stored coefficients are shifted by 1610. The selected
positions have positive sign and the others negative sign.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

open Binary

/-- All coefficients are in the range supported by the comparison. -/
@[expose]
def Small (l : List ℕ) : Prop := ∀ d < 25, l.getD d 0 ≤ 3220

theorem real_small : Small real := by
  have h : ∀ d : Fin 25, real.getD d.val 0 ≤ 3220 := by decide +kernel
  exact fun d hd => h ⟨d,hd⟩

theorem imag_small : Small imag := by
  have h : ∀ d : Fin 25, imag.getD d.val 0 ≤ 3220 := by decide +kernel
  exact fun d hd => h ⟨d,hd⟩

/-- Read the coefficient in the chosen direction before recentering. -/
@[expose]
def entry (l : List ℕ) (z : ℕ × ℕ) (d : ℕ) := l.getD ((z.1*d+z.2)%25) 0

/-- The twelve coefficients in slot order. -/
@[expose]
def sequence (xs l : List ℕ) (z : ℕ × ℕ) (s : ℕ) := entry l z (xs.getD s 0)

/-- The unsigned size of the coefficient. -/
@[expose]
def amplitude (v : ℕ) := if v > 1610 then v-1610 else 1610-v

/-- The positive part of the contribution to a given mask. -/
@[expose]
noncomputable def gain (v s a : ℕ) :=
  if v > 1610 then (v-1610) * (if pick a s then 1 else 0)
  else (1610-v) * (1 - if pick a s then 1 else 0)

/-- One bit for each choice which uses this slot. -/
@[expose]
noncomputable def pattern (s : ℕ) := pack 17 (fun a => if pick a s then 1 else 0) 462

variable {l : List ℕ} {d s : ℕ}

theorem pattern_at (hs : s < 12) : patterns.getD s 0 = pattern s := by
  simp only [patterns_eq, List.getD, List.getElem?_map,
    List.getElem?_eq_getElem (show s < (List.range 12).length by simpa using hs),
    List.getElem_range]
  rfl

theorem pattern_complement (s : ℕ) :
    units 462 - pattern s = pack 17 (fun a => 1 - if pick a s then 1 else 0) 462 := by
  rw [units_eq, pattern]
  exact pack_sub fun a _ => by split <;> decide

theorem entry_le (hl : Small l) (z : ℕ × ℕ) (d : ℕ) : entry l z d ≤ 3220 :=
  hl _ (Nat.mod_lt _ (by decide))

theorem entry_eq (hl : Small l) (z : ℕ × ℕ) (hd : d < 25) :
    (weights l z >>> (12*d)) &&& 4095 = entry l z d := by
  have hh (i : ℕ) (_ : i < 25) : entry l z i < 2^12 := (entry_le hl z i).trans_lt (by decide)
  rw [Nat.mul_comm 12 d, show 4095 = 2^12-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact piece_pack (by decide) hh hd

theorem contribution_eq (hl : Small l) (z : ℕ × ℕ) (hd : d < 25) (s : ℕ) :
    contribution (weights l z) (d,pattern s) =
      (pack 17 (gain (entry l z d) s) 462, amplitude (entry l z d)) := by
  simp only [contribution, entry_eq hl z hd, amplitude]
  split
  next h =>
    rw [pattern, scale]
    congr 2
    funext i
    simp only [gain, h, ite_true]
  next h =>
    rw [pattern_complement, scale]
    congr 2
    funext i
    simp only [gain, h, ite_false]

end ConductorDescent.Pentagon.Positive
