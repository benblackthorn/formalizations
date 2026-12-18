module

public import ConductorDescent.Census24.Signatures

/-!
# Comparing halves of a split

For a fixed parent, equality of one half forces equality of the
other by cancellation. The same argument works with exchanges.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

namespace Windows

open Nineteen.SignedKeys renaming value → number

/-- Select one of the two halves of a split. -/
@[expose]
def position (r : ℕ) (e : Bool) (j : ℕ) : ℕ := if e then j+r else j

/-- All multiplicity bits of a half, with the first digit least significant. -/
@[expose]
def half (ps : Batch) (b : Bank) (r : ℕ) (e : Bool) (k : ℕ) : ℕ :=
  cells ps b r (position r e (k/10)) ((k/2)%5) (k%2)

/-- Integer for the selected half. -/
@[expose]
def code (ps : Batch) (b : Bank) (r i : ℕ) (e : Bool) :=
  number (half ps b r e) (10*r) i

/-- Equality on the indicated half of each of two tables. -/
@[expose]
def Matches (r : ℕ) (x y : Counts) (e f : Bool) : Prop :=
  ∀ j < r, pack (x (position r e j)) = pack (y (position r f j))

variable {r i j k d : ℕ} {ps : Batch} {p : Node} {b : Bank} {x y : Counts} {e f : Bool}
  {a : Frame}

theorem position_lt (e : Bool) (hj : j < r) : position r e j < 2*r := by
  unfold position
  split <;> omega

theorem Split.sum (hx : Split r a x) (e : Bool) (hj : j < r) :
    pack (x (position r e j)) + pack (x (position r (!e) j)) = a j := by
  cases e
  · exact hx.joins j hj
  rw [Nat.add_comm]
  exact hx.joins j hj

theorem Matches.other (h : Matches r x y e f) (hx : Split r a x) (hy : Split r a y) :
    Matches r x y (!e) (!f) := by
  intro j hj
  have he := (hx.sum e hj).trans (hy.sum f hj).symm
  rw [h _ hj, Nat.add_left_cancel_iff] at he
  exact he

theorem Matches.at_digit (h : Matches r x y e f) (hr : Late r)
    (hx : Split r a x) (hy : Split r a y) (hj : j < r) (hd : d < 5) :
    x (position r e j) d = y (position r f j) d := by
  rw [← field_pack (f := x (position r e j))
    (fun _ ht => (hx.bound hr (position_lt _ hj) ht).trans_lt (by decide)) hd,
    h _ hj, field_pack (fun _ ht => (hy.bound hr (position_lt _ hj) ht).trans_lt (by decide)) hd]

theorem Matches.agree (h : Matches r x y false false) (hr : Late r)
    (hx : Split r a x) (hy : Split r a y) : Agree r x y := by
  intro j hj d hd
  by_cases he : j < r
  · exact h.at_digit hr hx hy he hd
  have ht := (h.other hx hy).at_digit (j := j-r) hr hx hy (by omega) hd
  simpa only [position, Bool.not_false, ite_true, Nat.sub_add_cancel (by omega : r ≤ j)] using ht

private theorem PairBits.bit {g : ℕ → ℕ} {n : ℕ} (h : PairBits g i n) (hk : k < 2) :
    (g k).testBit i = n.testBit k := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact h.first
  exact h.second

theorem Written.half_eq (hw : Written ps p b r i) (hv : Written ps p b r j) (hr : Late r)
    (hs : source p b i = source p b j)
    (hm : Matches r (decoded p b r i) (decoded p b r j) e f) :
    code ps b r i e = code ps b r j f := by
  have hj := hv.split
  rw [← hs] at hj
  apply eq_number
  intro k hk
  have hu : k/10 < r := by omega
  have hd := Nat.mod_lt (k/2) (by decide : 0 < 5)
  have ht := Nat.mod_lt k (by decide : 0 < 2)
  rw [half, half, (hw.bits _ (position_lt _ hu) _ hd).bit ht,
    (hv.bits _ (position_lt _ hu) _ hd).bit ht, hm.at_digit hr hw.split hj hu hd]

end Windows

end ConductorDescent.Census24
