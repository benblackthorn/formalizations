module

public import ConductorDescent.Applications.PentagonWords
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Compressing the rows in time

At a divisor of twenty-four keep just the contents of each
residue class of sites. A product count on these columns pools
the original product counts at all lags in a residue class.
-/

public section

namespace ConductorDescent.Pentagon

/-- Multiplicities indexed by time column and full digit. -/
abbrev Frame (q m : ℕ) := ZMod m → Digit q → ℕ

variable {q m : ℕ}

/-- Group sites into time columns. -/
@[expose]
def columns (m : ℕ) (u : Word q) : Frame q m :=
  fun j d => ∑ i, if (i.val : ZMod m) = j then if u i = d then 1 else 0 else 0

/-- Product count at a fixed column lag and digit difference. -/
@[expose]
def edge [NeZero q] [NeZero m] (F : Frame q m) (t : ZMod m) (d : Digit q) : ℕ :=
  ∑ j, ∑ x, F j x * F (j-t) (x-d)

theorem residue_sub (hm : m ∣ 24) (i j : ZMod 24) :
    (↑(i-j).val : ZMod m) = ↑i.val - ↑j.val := by
  let f := ZMod.castHom hm (ZMod m)
  have he (k : ZMod 24) : f k = k.val := by
    rw [← map_natCast f, ZMod.natCast_zmod_val]
  rw [← he, map_sub, he, he]

variable [NeZero m]

theorem sum_columns (u : Word q) (d : Digit q) : ∑ j, columns m u j d = number u d := by
  simp only [columns]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq, number]

private theorem read_sum [NeZero q] (u : Word q) (f : Frame q m) :
    ∑ j, ∑ x, columns m u j x * f j x = ∑ i, f i.val (u i) := by
  have he (j : ZMod m) :
      ∑ x, columns m u j x * f j x = ∑ i, if (i.val : ZMod m) = j then f j (u i) else 0 := by
    simp only [columns, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (i.val : ZMod m) = j
    · simp only [ite_eq_left h, ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq]
    simp only [ite_eq_right h, zero_mul, Finset.sum_const_zero]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]

theorem edge_columns [NeZero q] (hm : m ∣ 24) (u : Word q) (j : ZMod m) (d : Digit q) :
    edge (columns m u) j d = ∑ t : ZMod 24, if (t.val : ZMod m) = j then
      number (fun i => u i-u (i-t)) d else 0 := by
  rw [edge, read_sum u (fun a b => columns m u (a-j) (b-d))]
  have hh (t : ZMod 24) : (if (t.val : ZMod m) = j then
      number (fun i => u i-u (i-t)) d else 0) = ∑ i, if (t.val : ZMod m) = j then
        if u i-u (i-t) = d then 1 else 0 else 0 := by
    by_cases he : (t.val : ZMod m) = j <;> simp [he, number]
  simp_rw [hh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [columns, ← Equiv.sum_comp (Equiv.subLeft i)]
  simp only [Equiv.subLeft_apply, residue_sub hm, sub_right_inj]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : u (i-t) = u i-d ↔ u i-u (i-t) = d := by rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add',
    eq_comm]
  simp only [he]

end ConductorDescent.Pentagon
