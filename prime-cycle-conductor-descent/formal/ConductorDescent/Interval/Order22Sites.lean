module

public import ConductorDescent.Interval.StrictSingle
public import ConductorDescent.SmallNorm.EdgeRatios

/-!
# The singleton and three seven-blocks

A partition at the seventh power records the four classes
of sites. For a nonidentity label its products at any lag
are counted by directed cuts between distinct classes.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

open SmallNorm

/-- The singleton in position zero, followed by three full blocks. -/
@[expose]
def widths : Fin 4 → ℕ := ![1, 7, 7, 7]

variable {k : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {z : ℂ}

/-- A fixed assignment of sites and their seventh powers. -/
abbrev Table (A : G → ℂ) := PowerPartition 7 A widths

theorem table (n : Fintype.card G = 22) (h : Strict.Triple k 7 A) :
    Nonempty (Table A) := by
  obtain ⟨_, ⟨_, a, _, _, ⟨_, _, b, _, c, _, rfl⟩, rfl⟩, eq⟩ := h.plus (by omega)
  apply power_partition ![1, a ^ 7, b ^ 7, c ^ 7]
  have p : Nat.Prime 7 := by decide
  rw [eq, Multiset.map_add, Multiset.map_add, Multiset.map_add, cycle_repeat p (dvd_refl _),
    cycle_repeat p (dvd_refl _), cycle_repeat p (dvd_refl _), Fin.sum_univ_four,
    Multiset.map_singleton, one_pow, add_assoc, add_assoc]
  rfl

/-- The sites assigned to the indicated block. -/
@[expose]
noncomputable def sites (U : Table A) (i : Fin 4) : Finset G :=
  univ.filter fun x => U.site x = i

theorem nz (hk : k ≠ 0) (row : IsRow k A) (U : Table A) (i : Fin 4) : U.value i ≠ 0 := by
  have pos : ∀ j, 0 < widths j := by decide
  obtain ⟨x, hx⟩ := card_pos.mp ((pos i).trans_eq (U.width i).symm)
  rw [← (mem_filter.mp hx).2, ← U.powered]
  exact pow_ne_zero _ (letter_ne_zero hk (row _))

variable [Group G]

theorem products_sum (hk : k ≠ 0) (row : IsRow k A) (U : Table A) (ne : z ≠ 1) (t : G) :
    powerCount 7 z (products t A) =
      ∑ e ∈ univ.offDiag, if U.value e.1 / U.value e.2 = z then
        cuts (sites U e.1) (sites U e.2) t else 0 := by
  have hit (x : G) : (A x * star (A (x * t))) ^ 7 = z ↔
      U.site x ≠ U.site (x * t) ∧ U.value (U.site x) / U.value (U.site (x * t)) = z := by
    rw [star_eq_inv hk (row _), ← div_eq_mul_inv, div_pow, U.powered, U.powered]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    intro e
    exact ne (h.symm.trans (by rw [e, div_self (nz hk row U _)]))
  have each (e : Fin 4 × Fin 4) : cuts (sites U e.1) (sites U e.2) t =
      ∑ x, if (U.site x, U.site (x * t)) = e then 1 else 0 := by
    cases e
    simp only [cuts, sites, filter_filter, mem_filter, mem_univ, true_and, card_filter,
      Prod.mk.injEq]
  rw [← sum_filter, products, powerCount_row]
  simp_rw [each]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_ite_eq]
  simp only [hit, mem_filter, mem_offDiag, mem_univ, true_and]

end ConductorDescent.Interval.Order22
