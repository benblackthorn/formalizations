module

import ConductorDescent.Interval.NineChart
public import ConductorDescent.Interval.Small.Nine.Force

/-!
# Normalizing the two digits of the time group
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

/-- Choose the high digit so that the carry is zero or one. -/
@[expose]
def carry (m i : Fin 3) : Fin 3 := if i = 2 then m else 0

/-- Two ternary coordinates on the time group with carry m on crossing the last fibre. -/
structure Grid (G : Type u) [Group G] (m : Fin 3) where
  /-- Bijection from the fibre index and its internal position to the time group. -/
  cell : Fin 3 × Fin 3 ≃ G
  base : cell (0,0) = 1
  up : ∀ i j, cell (i,j) * cell (0,1) = cell (i,j+1)
  across : ∀ i j k, cell (i,j) * cell (1,k) = cell (i+1,j+k+carry m i)

private theorem orient (c : Nine.F) :
    ∃ (m : Fin 3) (e : Fin 3 ≃ Nine.F), m.val < 2 ∧ e 0 = 0 ∧
      (∀ i j : Fin 3, e (j+1) - e j + Nine.debt c i i = e 1) ∧
      (∀ i j k : Fin 3, e (j+k+carry m i) - e j + Nine.debt c (i+1) i = e k) := by
  have cases : c = 0 ∨ c = 1 ∨ c = 2 :=
    (by decide +kernel : ∀ a : Nine.F, a = 0 ∨ a = 1 ∨ a = 2) c
  rcases cases with rfl | rfl | rfl
  · exact ⟨0, Equiv.refl (Fin 3), by decide +kernel⟩
  · exact ⟨1, Equiv.refl (Fin 3), by decide +kernel⟩
  exact ⟨1, Equiv.neg (Fin 3), by decide +kernel⟩

theorem grid_of_card {H : Type u} [CommGroup H] [Fintype H] (size : Fintype.card H = 9) :
    ∃ m : Fin 3, m.val < 2 ∧ Nonempty (Grid H m) := by
  obtain ⟨π, hp⟩ := Nine.further size
  obtain ⟨C⟩ := Nine.chart size hp
  obtain ⟨m,e,hm,z,up,across⟩ := orient C.carry
  let f := (Equiv.prodCongr (Equiv.refl (Fin 3)) e).trans C.cell
  refine ⟨m,hm,⟨⟨f, ?_, ?_, ?_⟩⟩⟩
  · change C.cell (0, e 0) = 1
    rw [z, C.base]
  · intro i j
    rw [mul_comm, ← eq_mul_inv_iff_mul_eq]
    change C.cell (0,e 1) = C.cell (i,e (j+1)) * (C.cell (i,e j))⁻¹
    rw [C.difference, sub_self, up]
  intro i j k
  rw [mul_comm, ← eq_mul_inv_iff_mul_eq]
  change C.cell (1,e k) = C.cell (i+1,e (j+k+carry m i)) * (C.cell (i,e j))⁻¹
  rw [C.difference, add_sub_cancel_left, across]

end ConductorDescent.Interval.Small.NineSites
