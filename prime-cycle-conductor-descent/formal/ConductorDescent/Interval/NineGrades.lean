module

public import ConductorDescent.Interval.NineBinary

/-!
# The grade columns from one overlap

Each time contains three letters. For one row, the
overlap of the ones exceeds that of the zeros by
three. Among products starting at grade one, the
others give the directed column to grade zero.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Finset Digits

variable {H : Type v} [Fintype H] {A : H → Fin 49 → ℕ} {D : H → Fin 7 → ℕ}

/-- A binary row on the order-nine quotient. -/
@[expose]
def Binary (A : H → Fin 49 → ℕ) (D : H → Fin 7 → ℕ) : Prop :=
  Frame 3 (counts (0,1,1) 1) A D

theorem Binary.absent (a : Binary A D) (y : H) {j : Fin 7} (z : j ≠ 0) (o : j ≠ 1) :
    D y j = 0 := by
  have h := a.totals j
  rw [Prism.sparse j z o] at h
  have l : D y j ≤ ∑ t, D t j :=
    single_le_sum (f := fun t => D t j) (fun _ _ => Nat.zero_le _) (mem_univ y)
  omega

theorem Binary.empty (a : Binary A D) (y : H) {j : Fin 7} (z : j ≠ 0) (o : j ≠ 1)
    (c : Fin 7) : A y (join j c) = 0 := by
  have h := a.absent y z o
  rw [a.fold] at h
  have l : A y (join j c) ≤ ∑ t, A y (join j t) :=
    single_le_sum (f := fun t => A y (join j t)) (fun _ _ => Nat.zero_le _) (mem_univ c)
  omega

private theorem Binary.two (a : Binary A D) (y : H) (w : Fin 7 → ℕ) :
    (∑ j, D y j * w j) = D y 0 * w 0 + D y 1 * w 1 := by
  rw [← sum_subset (subset_univ ({0,1} : Finset (Fin 7)))]
  · rw [sum_pair (by decide : (0 : Fin 7) ≠ 1)]
  intro i _ ne
  simp only [mem_insert,mem_singleton,not_or] at ne
  rw [a.absent y ne.1 ne.2,zero_mul]

theorem Binary.size (a : Binary A D) (y : H) : D y 0 + D y 1 = 3 := by
  simpa only [mul_one,Frame.size a] using (a.two y fun _ => 1).symm

variable [Group H]

theorem Binary.columns (a : Binary A D) (t : H) :
    let c := dot (fun y => D y 1) t
    mass D t 1 + c = 42 ∧ mass D t 0 + 3 = 2*c := by
  let c := dot (fun y => D y 1) t
  have off : mass D t 1 = ∑ y, D y 1 * D (y*t) 0 := by
    rw [mass,sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [a.two,a.absent _ (by decide : (0-1 : Fin 7) ≠ 0) (by decide),mul_zero,
      zero_add,sub_self]
  have on : mass D t 0 = ∑ y, (D y 0 * D (y*t) 0 + D y 1 * D (y*t) 1) := by
    rw [mass,sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [a.two,sub_zero,sub_zero]
  have one : (∑ y, D y 1) = 14 := a.totals 1
  have zero : (∑ y, D y 0) + 1 = 14 := a.totals 0
  have u : mass D t 1 + c = 42 := by
    rw [off,show c = ∑ y, D y 1 * D (y*t) 1 from rfl,← sum_add_distrib]
    simp only [← mul_add,a.size,← sum_mul,one]
    rfl
  have v : (∑ y, D y 0 * D (y*t) 0) + mass D t 1 = 39 := by
    rw [off,← sum_add_distrib]
    simp only [← add_mul,a.size,← mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulRight t) (fun y => D y 0)] at zero
    simp only [Equiv.coe_mulRight] at zero
    omega
  rw [sum_add_distrib] at on
  exact ⟨u,by dsimp only [c,dot] at u ⊢; omega⟩

end ConductorDescent.Interval.Nine
