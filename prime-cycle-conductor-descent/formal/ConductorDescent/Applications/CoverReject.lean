module

public import ConductorDescent.Applications.CoverWitness
public import ConductorDescent.Applications.CoverEntries

/-!
# Soundness of a singleton rejection

For a paired table the symmetry bound holds at each singleton.
The numerical test reads precisely those inequalities and
therefore cannot reject this table.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

variable {M : ℕ} {T : Finset (ZMod 29)} {z x y : ZMod 29}

private theorem reflected_value (d i : ZMod 29) :
    (d + d - i).val = (2 * d.val + 29 - i.val) % 29 := by
  rw [← ZMod.val_natCast, Nat.cast_sub (by have := i.val_lt; omega), Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ZMod.natCast_self, add_zero, two_mul]

theorem acceptable (h : Mask M T) (hs : (firstRow z x y).card = 5) (ht : T.card ≤ 20)
    (hp : Partner (firstRow z x y) T) :
    rejects z.val x.val y.val T.card M = false := by
  let f := entries z.val x.val y.val M
  let U := firstRow z x y
  have he (i : ZMod 29) : f i.val = differenceCount U T i := read_entries h hs _
  have hz (i : ZMod 29) : (f i.val != 0) = true ↔ i ∈ differenceSet U T := by
    rw [he, ← differenceCount_pos]
    simp [Nat.pos_iff_ne_zero]
  have h₁ (i : ZMod 29) : partialAt f i.val = true ↔ i ∈ interior U T := by
    rw [partialAt, Bool.and_eq_true, hz, he, interior, mem_filter]
    simp
  have h₂ (d i : ZMod 29) : both f d.val i.val = true ↔
      i ∈ symmetricPart (interior U T) d := by
    rw [both, ← reflected_value, Bool.and_eq_true, h₁, h₁, symmetricPart, mem_filter]
  let e := if (differenceSet U T).card < T.card + 5 then 2 else 0
  have hh (i : ℕ) (hi : i < 29) :
      (f i != 1 || decide (7 ≤ weight (both f i) 29 + e)) = true := by
    let d : ZMod 29 := ↑i
    have hd : d.val = i := (ZMod.val_natCast 29 i).trans (Nat.mod_eq_of_lt hi)
    rw [← hd, he]
    by_cases ha : differenceCount U T d = 1
    · rw [Bool.or_eq_true]
      right
      rw [decide_eq_true_eq, tally (f := both f d.val) (h₂ d)]
      exact hp.room hs ht ha
    simp [ha]
  have hw := tally (f := fun i => f i != 0) hz
  unfold f at hw
  simp only [rejects, hw]
  suffices ht' : below (fun i => f i != 1 || decide (7 ≤ weight (both f i) 29 + e)) 29 =
      true by exact congrArg Bool.not ht'
  suffices h' : ∀ n ≤ 29, below (fun i => f i != 1 ||
      decide (7 ≤ weight (both f i) 29 + e)) n = true from h' 29 le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih => rw [below, hh n hn, Bool.true_and, ih (by omega)]

end ConductorDescent.ThinProducts
