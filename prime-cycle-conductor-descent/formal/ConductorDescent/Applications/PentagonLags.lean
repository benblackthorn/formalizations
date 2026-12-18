module

public import ConductorDescent.Applications.PentagonFrames
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A joint identity on every pair of columns

At a fixed label compare two full digits. The difference of their
pooled counts after the lag-zero correction is independent of the
column lag. The row corrections contribute the same constant at
each lag because the fibres of time reduction have equal size.
-/

public section

namespace ConductorDescent.Pentagon

variable {q m : ℕ} [NeZero m]

private def lengthAt (j : ZMod m) : ℤ :=
  ∑ t : ZMod 24, if (t.val : ZMod m) = j then 1 else 0

private theorem same_length (hm : m ∣ 24) (j k : ZMod m) : lengthAt j = lengthAt k := by
  let f := ZMod.castHom hm (ZMod m)
  have he (i : ZMod 24) : f i = i.val := by
    rw [← map_natCast f, ZMod.natCast_zmod_val]
  let a : ZMod 24 := (j-k).val
  have ha : f a = j-k := by
    rw [show a = ((j-k).val : ZMod 24) from rfl, map_natCast, ZMod.natCast_zmod_val]
  rw [lengthAt, lengthAt, ← Equiv.sum_comp (Equiv.addRight a)]
  have hh (i : ZMod 24) : (Equiv.addRight a) i = i+a := rfl
  have hs (x : ZMod m) : x+(j-k) = j ↔ x = k := by
    rw [add_sub_left_comm, add_eq_left, sub_eq_zero]
  simp only [hh, ← he, map_add, ha, hs]

omit [NeZero m] in
private theorem counts_zero (j : ZMod m) :
    (∑ t : ZMod 24, if (t.val : ZMod m) = j then (mark t : ℤ) else 0) = mark j := by
  rw [Finset.sum_eq_single 0]
  · simp [mark, eq_comm]
  · intro t _ ht
    simp [mark, ht]
  simp

variable [NeZero q]

/-- Remove the diagonal term from the column edge count. -/
@[expose]
def charge (F : Frame q m) (j : ZMod m) (d : Digit q) : ℤ :=
  (edge F j d : ℤ) - 25 * (mark j : ℤ) * (mark d : ℤ)

/-- Equal digit comparisons on the two rows taken together. -/
@[expose]
def Linked (F G : Frame q m) : Prop :=
  ∀ j k d e, 5*d = 5*e →
    charge F j d - charge F k d + (charge G j d - charge G k d) =
      charge F j e - charge F k e + (charge G j e - charge G k e)

private theorem total (hm : m ∣ 24) (u : Word q) (j : ZMod m) (d : Digit q) :
    (∑ t : ZMod 24, if (t.val : ZMod m) = j then level u t d else 0) =
      charge (columns m u) j d + lengthAt j * mark d := by
  rw [charge, edge_columns hm, ← counts_zero j, lengthAt, Nat.cast_sum,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : (t.val : ZMod m) = j
  · simp only [ite_eq_left h, level, Nat.cast_add, one_mul, add_sub_right_comm]
  simp only [ite_eq_right h, Nat.cast_zero, mul_zero, zero_mul, sub_zero, add_zero]

theorem Pooled.linked {u v : Word q} (h : Pooled u v) (hm : m ∣ 24) :
    Linked (columns m u) (columns m v) := by
  intro j k d e hd
  have hh (a : ZMod m) :
      charge (columns m u) a d + lengthAt a * mark d +
        (charge (columns m v) a d + lengthAt a * mark d) =
      charge (columns m u) a e + lengthAt a * mark e +
        (charge (columns m v) a e + lengthAt a * mark e) := by
    rw [← total hm, ← total hm, ← total hm, ← total hm, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split
    · exact h t d e hd
    rfl
  have hj := hh j
  have hk := hh k
  rw [same_length hm j k] at hj
  omega

theorem column_count (hm : m ∣ 24) (u : Word q) (j : ZMod m) :
    ∑ d, columns m u j d = 24/m := by
  have he (a : ZMod m) : (↑(∑ d, columns m u a d) : ℤ) = lengthAt a := by
    simp only [columns]
    rw [Finset.sum_comm, Nat.cast_sum, lengthAt]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (t.val : ZMod m) = a
    · simp only [ite_eq_left h, Fintype.sum_ite_eq, Nat.cast_one]
    simp only [ite_eq_right h, Finset.sum_const_zero, Nat.cast_zero]
  have hh (a : ZMod m) : ∑ d, columns m u a d = ∑ d, columns m u j d := by
    exact_mod_cast (he a).trans ((same_length hm a j).trans (he j).symm)
  have ht : (∑ a, ∑ d, columns m u a d) = 24 := by
    rw [Finset.sum_comm]
    simp_rw [sum_columns, number]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl (fun i _ => hh i), Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul] at ht
  exact Nat.eq_div_of_mul_eq_right (NeZero.ne m) ht

end ConductorDescent.Pentagon
