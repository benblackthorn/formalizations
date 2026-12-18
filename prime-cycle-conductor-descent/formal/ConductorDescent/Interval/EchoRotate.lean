module

public import ConductorDescent.Interval.EchoKeys
public import ConductorDescent.Interval.EchoSpec
import ConductorDescent.Interval.CrossRotate

/-!
# Reducing the common sum to a single sector

The shifts of grades one, two and five are i, twice i
and minus twice i. All moment equations and the exact
same-grade comparison are preserved.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

private theorem moved (i : Fin 7) (r s u v : Data) :
    cost (shift i r) (shift i s) (shift (-i) u) (shift (-i) v) = chi i * cost r s u v := by
  simp only [cost, shift, ← mul_add, reflect_shift, neg_neg]

theorem rotate {a b : K} {x r s u v : Data} (h : Laws a b x r s u v) (i : Fin 7) :
    Laws a b (shift i x) (shift (i+i) r) (shift (i+i) s)
      (shift (-(i+i)) u) (shift (-(i+i)) v) := by
  refine ⟨h.marks,?_,?_,?_,?_,?_⟩
  · simp only [shift, ← mul_add, reflect_shift, h.linear]
  · have eq : -(i+i) - (i+i) = i+(i+i) :=
      (by decide : ∀ j : Fin 7, -(j+j) - (j+j) = j+(j+j)) i
    simp only [shift, Cross.edge, ← mul_sub, reflect_shift, neg_neg, eq]
    rw [mul_mul_mul_comm, ← chi_add, ← mul_add, ← mul_add, h.third, mul_zero]
  · simp only [shift, ← mul_sub, Cross.edge, add_sub_cancel_right, h.first]
    ring
  · rw [moved, h.second]
    simp only [shift, ← mul_add, reflect_shift, neg_neg]
    ring
  simp only [shift, count_shift, h.equal]

private theorem reduce (x : K) : ∃ i : Fin 7, small (chi (i+i) * x) = true := by
  have all : ∀ j : Fin 729, let y : K := ⟨j.val, Nat.le_of_lt_succ j.isLt⟩;
      ∃ i : Fin 7, small (chi (i+i) * y) = true := by decide +kernel
  exact all ⟨x.val, Nat.lt_succ_of_le x.bound⟩

theorem normalize (r s : K) : ∃ i : Fin 7,
    let q := chi (i+i) * r + chi (i+i) * s
    q ∈ totals ∧ (q = 0 → small (chi (i+i) * r) = true) := by
  have mem {x : K} (h : small x = true) : x ∈ totals :=
    List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨⟨x.val, Nat.lt_succ_of_le x.bound⟩, List.mem_finRange _,rfl⟩,h⟩
  by_cases z : r+s = 0
  · obtain ⟨i,h⟩ := reduce r
    refine ⟨i,mem ?_,fun _ => h⟩
    rw [← mul_add, z, mul_zero]
    decide +kernel
  obtain ⟨i,h⟩ := reduce (r+s)
  rw [mul_add] at h
  refine ⟨i,mem h,fun e => False.elim (z ?_)⟩
  change chi (i+i) * r + chi (i+i) * s = 0 at e
  rw [← mul_add] at e
  have eq := congrArg (bar (chi (i+i)) * ·) e
  rwa [← mul_assoc, mul_comm _ (chi (i+i)), unit, one_mul, mul_zero] at eq

end ConductorDescent.Interval.Echo
