module

public import ConductorDescent.Applications.QuarterBook
public import ConductorDescent.Applications.ScalarEntry

/-!
# Encoding the two choices and the parent

Reserve nine bits for each choice and seven bits for
the parent position. All records on the first side of
a comparison precede the records on the second side.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels

/-- First record number on the second side. -/
@[expose]
def pivot (g : Group) := g.1.length * 262144

/-- The record number of a proposed pair of choices. -/
@[expose]
def code (i a b : ℕ) := i*262144 + a*512 + b

/-- Read the parent position. -/
@[expose]
def place (r : ℕ) := r/262144

/-- Read the choice on the even column. -/
@[expose]
def first (r : ℕ) := r/512%512

/-- Read the choice on the odd column. -/
@[expose]
def second (r : ℕ) := r%512

theorem code_eq (r : ℕ) : code (place r) (first r) (second r) = r := by
  unfold code place first second
  omega

variable {g : Group} {ds : Book} {i a b x : ℕ}

theorem read_code (i : ℕ) (ha : a < 462) (hb : b < 462) :
    place (code i a b) = i ∧ first (code i a b) = a ∧ second (code i a b) = b := by
  unfold code place first second
  omega

theorem code_lt (hi : i < 128) (ha : a < 462) (hb : b < 462) :
    code i a b < Scalar.capacity := by
  unfold code Scalar.capacity
  omega

theorem before (hi : i < g.1.length) (ha : a < 462) (hb : b < 462) :
    code i a b < pivot g := by
  unfold code pivot
  omega

theorem after (hi : g.1.length ≤ i) (a b : ℕ) : pivot g ≤ code i a b := by
  unfold code pivot
  omega

theorem Paid.left (h : Paid g ds) (hx : x ∈ g.1) :
    ∃ i < ds.length, i < g.1.length ∧ host g i = x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  refine ⟨i,by rw [h.size]; omega,hi,?_⟩
  rw [host, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem Paid.right (h : Paid g ds) (hx : x ∈ g.2) :
    ∃ i < ds.length, g.1.length ≤ i ∧ host g i = x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  refine ⟨g.1.length+i,by rw [h.size]; omega,by omega,?_⟩
  rw [host, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, Option.getD_some]

end ConductorDescent.Pentagon.Quarter
