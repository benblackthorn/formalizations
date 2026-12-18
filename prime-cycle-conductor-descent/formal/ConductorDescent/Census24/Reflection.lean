module

public import ConductorDescent.Census24.Refinement
public import ConductorDescent.Applications.CensusUnits

/-!
# Signed changes of variables

On a single row the direction and shift determine the source
column. Multiplication by the inverse scale permutes the five
counts within that column.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- A sign acting on time. -/
@[expose]
def direction (back : Bool) : ZMod 24 := if back then -1 else 1

/-- Its action on the three column indices. -/
@[expose]
def turn (back : Bool) (j : ℕ) : ℕ := if back then (3-j)%3 else j

/-- Inverse alphabet scale c, a time sign, and a shift. -/
@[expose]
def changeRow (back : Bool) (c : ZMod 5) (u : ℕ) (w : Word) : Word :=
  fun x => c^3 * shift u w (direction back * x)

/-- Apply this change to a compressed row. -/
@[expose]
def moved (back : Bool) (c : ZMod 5) (u : ℕ) (a : Frame) : Frame :=
  fun j => pack fun d => field (a ((turn back j + u)%3)) ((c*d).val)

theorem direction_sq (back : Bool) : direction back * direction back = 1 := by
  cases back <;> decide

private theorem turn_iff (back : Bool) (x : ZMod 24) {j : ℕ} (hj : j < 3) :
    (direction back * x).val % 3 = turn back j ↔ x.val % 3 = j := by
  have eq : ∀ b, ∀ y : ZMod 24, ∀ k : Fin 3,
      (direction b * y).val % 3 = turn b k.val ↔ y.val % 3 = k.val := by decide +kernel
  exact eq back x ⟨j,hj⟩

theorem change_bin (back : Bool) {c : ZMod 5} (hc : c ≠ 0) (u : ℕ) (w : Word)
    {j : ℕ} (hj : j < 3) (d : ZMod 5) :
    bin 3 (changeRow back c u w) j d = bin 3 w ((turn back j+u)%3) (c*d) := by
  have ht : turn back j < 3 := by unfold turn; split <;> omega
  have hd : ∀ a : ZMod 5, a ≠ 0 → ∀ x y, a^3*x = y ↔ x = a*y := by decide +kernel
  rw [← bin_shift (by decide : 3 ∣ 24) ht w u, bin, bin, card_filter, card_filter]
  rw [← Equiv.sum_comp (timePerm (direction_sq back))
    (fun x => if x.val % 3 = turn back j ∧ shift u w x = c*d then 1 else 0 : ZMod 24 → ℕ)]
  refine sum_congr rfl fun x _ => ?_
  change (if x.val % 3 = j ∧ changeRow back c u w x = d then 1 else 0) =
    if (direction back * x).val % 3 = turn back j ∧ shift u w (direction back * x) = c*d
    then 1 else 0
  simp only [turn_iff back x hj, changeRow, hd c hc]

theorem Reads.moved {a : Frame} {w : Word} (h : Reads 3 w a) (hw : Balanced w)
    (back : Bool) {c : ZMod 5} (hc : c ≠ 0) (u : ℕ) :
    Reads 3 (changeRow back c u w) (moved back c u a) := by
  intro j hj
  apply pack_congr
  intro d _
  rw [change_bin back hc u w hj]
  exact h.counts hw (Nat.mod_lt _ (by decide)) _

theorem change_inj (back : Bool) {c : ZMod 5} (hc : c ≠ 0) (u : ℕ) :
    Function.Injective (changeRow back c u) := by
  intro w v he
  funext x
  have h := congrFun he (direction back * (x-u))
  simp only [changeRow, shift, ← mul_assoc, direction_sq, one_mul, sub_add_cancel] at h
  have inj : ∀ a : ZMod 5, a ≠ 0 → ∀ x y, a^3*x = a^3*y → x = y := by decide +kernel
  exact inj c hc _ _ h

end ConductorDescent.Census24
