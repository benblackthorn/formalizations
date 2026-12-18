module

public import ConductorDescent.SmallNorm.EightReading
public import ConductorDescent.SmallNorm.CycleLengths
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.Interval.TriangleLists

/-!
# Coordinates for the free blocks

A free block of length p in the base is specified by an offset
modulo 105 / p. Otherwise its own multiplier can serve as the
external phase. This realizes all relative phases of a triangle
and a pentagon by just twenty-two codes.
-/

public section

namespace ConductorDescent.SmallNorm.Eight

open Boundary Finset

variable {a b ξ z : ℂ} {p s k : ℕ} {X : Multiset ℂ}

theorem cycle_by_power (pp : p.Prime) (na : a ≠ 0) (nb : b ≠ 0)
    (eq : a ^ p = b ^ p) : cycleBag p a = cycleBag p b := by
  ext x
  rw [Interval.Triangles.cycle_multiplicity pp na, Interval.Triangles.cycle_multiplicity pp nb,
    eq]

theorem row_array {n : ℕ} (A : Fin n → ℂ) : rowBag A = ∑ i, ({A i} : Multiset ℂ) := by
  rw [rowBag, ← Multiset.sum_map_singleton (univ.val.map A), Multiset.map_map]
  rfl

theorem array_eight (ξ z a : ℂ) (i j l m n r u v : ℕ) :
    rowBag (fun t : Fin 8 => a * read ξ z (![i, j, l, m, n, r, u, v] t)) =
      ({a * read ξ z i} + {a * read ξ z j} + {a * read ξ z l} + {a * read ξ z m} +
      {a * read ξ z n} + {a * read ξ z r} + {a * read ξ z u} + {a * read ξ z v} : Multiset ℂ) := by
  rw [row_array, Fin.sum_univ_eight]
  rfl

theorem array_three (h : IsPrimitiveRoot ξ 105) (a : ℂ) :
    cycleBag 3 a = ({a} + {a * ξ ^ 35} + {a * ξ ^ 70} : Multiset ℂ) := by
  rw [cycle_generator (h.pow (by decide) (by decide : 105 = 35 * 3)), row_array,
    Fin.sum_univ_three]
  simp only [← pow_mul]
  norm_num

theorem array_five (h : IsPrimitiveRoot ξ 105) (a : ℂ) :
    cycleBag 5 a = ({a} + {a * ξ ^ 21} + {a * ξ ^ 42} + {a * ξ ^ 63} +
      {a * ξ ^ 84} : Multiset ℂ) := by
  rw [cycle_generator (h.pow (by decide) (by decide : 105 = 21 * 5)), row_array,
    Fin.sum_univ_five]
  simp only [← pow_mul]
  norm_num

theorem array_seven (h : IsPrimitiveRoot ξ 105) (a : ℂ) :
    cycleBag 7 a = ({a} + {a * ξ ^ 15} + {a * ξ ^ 30} + {a * ξ ^ 45} +
      {a * ξ ^ 60} + {a * ξ ^ 75} + {a * ξ ^ 90} : Multiset ℂ) := by
  rw [cycle_generator (h.pow (by decide) (by decide : 105 = 15 * 7)), row_array,
    Fin.sum_univ_seven]
  simp only [← pow_mul]
  norm_num

theorem read_base (ξ z : ℂ) {i : ℕ} (hi : i < 105) : read ξ z i = ξ ^ i := by
  rw [read, Nat.div_eq_of_lt hi, ite_eq_left rfl, one_mul, Nat.mod_eq_of_lt hi]

theorem spare : External (-1) := by
  constructor
  · simp
  norm_num

theorem free_block (h : IsPrimitiveRoot ξ 105) (pp : p.Prime) (step : s * p = 105)
    (ha : a * star a = 1) (hb : b * star b = 1) :
    ∃ t : Fin (s + 1), ∃ z c : ℂ, External z ∧ cycleBag p b = cycleBag p c ∧
      ∀ i, a * read ξ z (place (offset t) i) = c * ξ ^ i := by
  have na : a ≠ 0 := by intro e; simp [e] at ha
  have nb : b ≠ 0 := by intro e; simp [e] at hb
  have lo : 0 < s := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, zero_mul] at step; omega
  have high : s ≤ 105 := step ▸ Nat.le_mul_of_pos_right s pp.pos
  by_cases base : (b / a) ^ 105 = 1
  · obtain ⟨n, _, eq⟩ := h.eq_pow_of_pow_eq_one base
    let t : Fin (s + 1) := ⟨n % s, by have := Nat.mod_lt n lo; omega⟩
    have ht : t.val < s := Nat.mod_lt _ lo
    have off : (offset t).val = n % s := by rw [offset, dite_eq_left ⟨ht, by omega⟩]
    refine ⟨t, -1, a * ξ ^ (n % s), spare, ?_, fun i => ?_⟩
    · apply cycle_by_power pp nb (mul_ne_zero na (pow_ne_zero _ (h.ne_zero (by decide))))
      have same : (ξ ^ (n % s)) ^ p = (ξ ^ n) ^ p := by
        rw [pow_right_comm, mod_power (h.pow (by decide) ((Nat.mul_comm p s).trans step).symm),
          pow_right_comm]
      rw [mul_pow, same, eq, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ na)]
    have lt : (offset t).val < 105 := off.trans_lt ((Nat.mod_lt n lo).trans_le high)
    rw [place, ite_eq_right (by omega : (offset t).val ≠ 105),
      read_base _ _ (Nat.mod_lt _ (by decide)), mod_power h, off, pow_add, mul_assoc]
  let t : Fin (s + 1) := ⟨s, Nat.lt_succ_self _⟩
  have off : (offset t).val = 105 := by
    rw [offset, dite_eq_right (by simp [t])]
    rfl
  refine ⟨t, b / a, b, ⟨?_, base⟩, rfl, fun i => ?_⟩
  · rw [star_div₀, div_mul_div_comm, hb, ha, div_one]
  rw [place, ite_eq_left off, read, ite_eq_right (by omega : (105 + i % 105) / 105 ≠ 0),
    Nat.add_mod_left, Nat.mod_mod, mod_power h, ← mul_assoc, mul_div_cancel₀ _ na]

theorem root_unit (hk : 0 < k) (ha : a ∈ roots k) : a * star a = 1 := by
  rw [star_eq_inv hk.ne' ha, mul_inv_cancel₀ (letter_ne_zero hk.ne' ha)]

theorem first_fits (h : IsPrimitiveRoot ξ 105) (hk : 0 < k) (shape : Two k 3 5 X) :
    ∃ t : Fin (21 + 1), Fits ξ (first (offset t)) X := by
  obtain ⟨_, _, a, ha, b, hb, rfl⟩ := shape
  obtain ⟨t, z, c, hz, eq, block⟩ := free_block h (by decide : Nat.Prime 5) (s := 21)
    rfl (root_unit hk ha) (root_unit hk hb)
  refine ⟨t, a, z, root_unit hk ha, hz, ?_⟩
  rw [eq, array_three h, array_five h, first, array_eight]
  simp only [block]
  rw [read_base _ _ (by decide : 0 < 105), read_base _ _ (by decide : 35 < 105),
    read_base _ _ (by decide : 70 < 105), pow_zero, mul_one]
  ac_rfl

end ConductorDescent.SmallNorm.Eight
