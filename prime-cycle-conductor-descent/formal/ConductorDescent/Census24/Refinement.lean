module

public import ConductorDescent.Census24.Columns
public import ConductorDescent.Applications.CensusMoves

/-!
# Refining the time residues

At three, six or twelve columns a shift translates the column indices.
Doubling the column count splits each multiset into two parts of equal size.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- The three binary refinements of the census. -/
@[expose]
def Step (r : ℕ) : Prop := r = 3 ∨ r = 6 ∨ r = 12

variable {r j : ℕ}

theorem Step.pos (h : Step r) : 0 < r := by
  rcases h with rfl | rfl | rfl <;> decide

theorem Step.dvd (h : Step r) : r ∣ 24 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem Step.double (h : Step r) : 2*r ∣ 24 := by
  rcases h with rfl | rfl | rfl <;> decide

private theorem raised {x : ZMod 24} (hr : r ∣ 24) (hj : j < r) (k : ℕ) :
    (x + k).val % r = (j + k) % r ↔ x.val % r = j := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hr, Nat.add_mod,
    Nat.mod_mod_of_dvd _ hr, ← Nat.add_mod]
  exact ⟨fun h => Nat.mod_eq_of_modEq (Nat.ModEq.add_right_cancel' k h) hj,
    fun h => Nat.ModEq.add_right k (h.trans (Nat.mod_eq_of_lt hj).symm)⟩

theorem bin_shift (hr : r ∣ 24) (hj : j < r) (w : Word) (k : ℕ) (d : ZMod 5) :
    bin r (shift k w) j d = bin r w ((j+k)%r) d := by
  rw [bin, bin, card_filter, card_filter]
  rw [← Equiv.sum_comp (Equiv.addRight (k : ZMod 24))
    (fun x => if x.val % r = (j+k)%r ∧ w x = d then 1 else 0 : ZMod 24 → ℕ)]
  simp only [shift, Equiv.coe_addRight, raised hr hj]
  rfl

theorem column_shift (hr : r ∣ 24) (hj : j < r) (w : Word) (k : ℕ) :
    column r (shift k w) j = column r w ((j+k)%r) := by
  simp only [column, bin_shift hr hj]

theorem bin_split (hj : j < r) (w : Word) (d : ZMod 5) :
    bin r w j d = bin (2*r) w j d + bin (2*r) w (j+r) d := by
  simp only [bin, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have ht := Nat.mod_lt x.val (show 0 < 2*r by omega)
  rw [← Nat.mod_mul_left_mod x.val 2 r]
  rcases lt_or_ge (x.val % (2*r)) r with h | h
  · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega : ¬(x.val % (2*r) = j+r ∧ w x = d))]
    exact (Nat.add_zero _).symm
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : x.val % (2*r) - r < r),
    ite_eq_right (by omega : ¬(x.val % (2*r) = j ∧ w x = d)),
    Nat.zero_add]
  simp only [show x.val % (2*r) - r = j ↔ x.val % (2*r) = j+r by omega]

theorem column_split (hj : j < r) (w : Word) :
    column r w j = column (2*r) w j + column (2*r) w (j+r) := by
  simp only [column, bin_split hj, pack_add]

private theorem height (hr : Step r ∨ r = 24) (hj : j < r) :
    (univ.filter fun x : ZMod 24 => x.val % r = j).card = 24/r := by
  have hh : ∀ j : Fin r, (univ.filter fun x : ZMod 24 => x.val % r = j.val).card = 24/r := by
    rcases hr with (rfl | rfl | rfl) | rfl <;> decide +kernel
  exact hh ⟨j,hj⟩

theorem sum_column (hr : Step r ∨ r = 24) (hj : j < r) (w : Word) :
    bin r w j 0 + bin r w j 1 + bin r w j 2 + bin r w j 3 + bin r w j 4 = 24/r := by
  have he := sum_bin w r j (fun _ => 1)
  simp only [Nat.mul_one, ← card_filter, height hr hj] at he
  change (∑ d : Fin 5, (fun i : Fin 5 => bin r w j i) d) = 24/r at he
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty] at he
  simp only [Nat.add_assoc]
  exact he

end ConductorDescent.Census24
