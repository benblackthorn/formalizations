module

public import ConductorDescent.Interval.GramForm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# Orienting the roots

A vector of norm two has all its generator pairings between −2
and 2. Integral base-five weights on the generators give a linear
functional that is nonzero on every such vector and positive on
the generators themselves.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u}

private theorem digits (S : Finset I) :
    ∃ w : I → ℤ, (∀ i ∈ S, 0 < w i) ∧ ∀ f : I → ℤ,
      (∀ i ∈ S, -2 ≤ f i ∧ f i ≤ 2) →
      (∑ i ∈ S, w i * f i) = 0 → ∀ i ∈ S, f i = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨w, pos, sep⟩ := ih
    let v := fun i => if i = x then (1 : ℤ) else 5 * w i
    have free (i) (hi : i ∈ S) : v i = 5 * w i := ite_eq_right (ne_of_mem_of_not_mem hi hx)
    refine ⟨v, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | mem
      · simp [v]
      rw [free _ mem]
      have := pos i mem
      omega
    intro f bound zero
    have eq : ∑ i ∈ S, v i * f i = 5 * ∑ i ∈ S, w i * f i := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [free i hi, mul_assoc]
    rw [sum_insert hx, eq, show v x = 1 by simp [v], one_mul] at zero
    have low := bound x (mem_insert_self _ _)
    intro i hi
    rcases mem_insert.mp hi with rfl | mem
    · omega
    exact sep f (fun j hj => bound j (mem_insert_of_mem hj)) (by omega) i mem

namespace Data

variable [Fintype I] (A : Data I)

/-- Choose an integral regular direction for the simple-root descent. -/
theorem direction :
    ∃ u : V I, (∀ i, 0 < A.B u (atom i)) ∧
      ∀ x, A.B x x = 2 → A.B u x ≠ 0 := by
  obtain ⟨w, pos, sep⟩ := digits (univ : Finset I)
  let u : V I := ∑ i, w i • atom i
  have expand (x) : A.B u x = ∑ i, w i * A.B (atom i) x := by
    simp only [u, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨u, fun i => ?_, fun x hx eq => ?_⟩
  · rw [expand]
    apply sum_pos'
    · intro j hj
      apply mul_nonneg (pos j hj).le
      by_cases h : j = i
      · rw [h, A.diag]; decide
      exact (A.off _ _ h).elim (by omega) (by omega)
    exact ⟨i, mem_univ _, by rw [A.diag]; have := pos i (mem_univ _); omega⟩
  · rw [expand] at eq
    have all := sep _ (fun i _ => A.bounds (A.diag i) hx) eq
    have back (i : I) : A.B x (atom i) = 0 := (A.symm _ _).trans (all i (mem_univ _))
    have zero : A.B x x = 0 := by
      calc
        _ = A.B x (∑ i, x i • atom i) := congrArg (A.B x) (decompose x).symm
        _ = 0 := by simp only [map_sum, map_smul, back, smul_zero, sum_const_zero]
    omega

end Data

end ConductorDescent.Interval.Gram
