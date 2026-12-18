module

public import ConductorDescent.Census24.Stripes
public import ConductorDescent.Census24.Orientation

/-!
# Admissibility of a split

The two new columns have half the former height. Packing their
counts and adding them must reproduce the entry of the parent.
These conditions allow either half to be used as an address.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

namespace Windows

/-- For six or twelve columns, each column of a balanced word satisfies these conditions. -/
@[expose]
def Regular (r : ℕ) (a : Frame) : Prop := ∀ j < r,
  pack (field (a j)) = a j ∧ height (field (a j)) = 24/r ∧ ∀ d < 5, field (a j) d ≤ 5

/-- A full table of multiplicities compatible with the parent. -/
structure Split (r : ℕ) (a : Frame) (c : Counts) : Prop where
  size : ∀ j < 2*r, height (c j) = 24/(2*r)
  joins : ∀ j < r, pack (c j) + pack (c (j+r)) = a j

/-- Use the parent minus the first column as its second column. -/
@[expose]
def fill (r : ℕ) (a : Frame) (l : Counts) : Counts := fun j d =>
  if j < r then l j d else field (a (j-r)) d - l (j-r) d

variable {r j d : ℕ} {a : Frame} {c l : Counts} {w : Word}

theorem height_bound (f : ℕ → ℕ) (hd : d < 5) : f d ≤ height f := by
  unfold height
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> omega

theorem regular (hr : Late r) (hw : Balanced w) (ha : Reads r w a) :
    Regular r a := by
  intro j hj
  rw [ha j hj]
  have f (k : ℕ) (hk : k < 5) := field_column hw r j hk
  refine ⟨pack_congr f,?_,fun d hd => (f _ hd).trans_le (bin_le hw _ _ _)⟩
  simp only [height, f 0 (by decide), f 1 (by decide), f 2 (by decide), f 3 (by decide),
    f 4 (by decide)]
  exact sum_column (Or.inl hr.step) hj w

theorem split_actual (hr : Late r) (ha : Reads r w a) :
    Split r a (actual (2*r) w) := by
  refine ⟨fun j hj => sum_column hr.step.next hj w,?_⟩
  intro j hj
  exact (column_split hj w).symm.trans (ha _ hj).symm

theorem split_fill (hr : Late r) (ha : Regular r a)
    (hl : ∀ j < r, height (l j) = 24/(2*r))
    (he : ∀ j < r, ∀ d < 5, l j d ≤ field (a j) d) : Split r a (fill r a l) := by
  have sum_halves (j : ℕ) (hj : j < r) (d : ℕ) (hd : d < 5) :
      fill r a l j d + fill r a l (j+r) d = field (a j) d := by
    simp only [fill, hj, ite_true, show ¬j+r < r by omega, ite_false, Nat.add_sub_cancel,
      Nat.add_sub_of_le (he j hj d hd)]
  have low_size (j : ℕ) (hj : j < r) : height (fill r a l j) = 24/(2*r) := by
    simpa only [height, fill, hj, ite_true] using hl _ hj
  refine ⟨?_,?_⟩
  · intro k hk
    by_cases h : k < r
    · exact low_size _ h
    let j := k-r
    have hj : j < r := by unfold j; omega
    rw [show k = j+r from (Nat.sub_add_cancel (by omega)).symm]
    have s := sum_halves j hj
    have h₀ := s 0 (by decide)
    have h₁ := s 1 (by decide)
    have h₂ := s 2 (by decide)
    have h₃ := s 3 (by decide)
    have h₄ := s 4 (by decide)
    have hf := (ha j hj).2.1
    have hl' := low_size j hj
    have he : 24/r = 24/(2*r) + 24/(2*r) := by rcases hr with rfl | rfl <;> decide
    unfold height at hf hl' ⊢
    omega
  intro j hj
  rw [← pack_add, pack_congr (sum_halves _ hj), (ha _ hj).1]

theorem Split.bound (hc : Split r a c) (hr : Late r) (hj : j < 2*r) (hd : d < 5) :
    c j d ≤ 2 := by
  apply (height_bound _ hd).trans
  rw [hc.size _ hj]
  rcases hr with rfl | rfl <;> decide

theorem Split.member (hc : Split r a c) (hj : j < 2*r) :
    pack (c j) ∈ columnsOf (24/(2*r)) :=
  mem_columnsOf _ _ _ _ _ _ (hc.size _ hj)

theorem Split.fits (hc : Split r a c) (hr : Late r) (hj : j < 2*r) (x : ℕ) :
    fits (x + pack (c j)) x = true :=
  fits_add ((hc.bound hr hj (by decide)).trans (by decide))
    ((hc.bound hr hj (by decide)).trans (by decide))
    ((hc.bound hr hj (by decide)).trans (by decide))
    ((hc.bound hr hj (by decide)).trans (by decide))
    ((hc.bound hr hj (by decide)).trans (by decide)) x

end Windows

end ConductorDescent.Census24
