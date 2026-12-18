module

public import ConductorDescent.Interval.Crossings
public import ConductorDescent.Interval.Coefficients
import ConductorDescent.Interval.Normalization

/-!
# Crossings at odd height differences

Count the odd slots using the given completed-row partition. Odd differences
in each row are exactly crossings, in either direction, of its odd sites.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Fintype G]

/-- The sites whose integer heights are odd. -/
@[expose]
noncomputable def oddSites (u : G → ℤ) : Finset G := univ.filter fun x => Odd (u x)

private theorem aggregate_odd (u : G → ℤ) :
    ∑ i : Option G, (if Odd (i.elim 0 u) then 1 else 0) = (oddSites u).card := by
  rw [Fintype.sum_option]
  simp [oddSites, card_filter, -sum_boole]
  rfl

theorem odd_card {W : G → ℂ} {u : G → ℤ} {a : Fin 3 → ℤ}
    (pos : 0 < p) (h : CycleHeights p W u a) :
    (oddSites u).card = (oddSites a).card * p := by
  let : Fintype ↥(roots p) := (Set.finite_of_encard_eq_coe (encard_roots pos)).fintype
  have size : Fintype.card ↥(roots p) = p := by
    have card := encard_roots pos
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at card
    exact Nat.cast_injective card
  obtain ⟨e, _, he⟩ := h
  let f (i : Option G) := if Odd (i.elim 0 u) then (1 : ℕ) else 0
  have term (i : Option (Fin 3)) (z : ↥(roots p)) :
      f (e (i, z)) = if Odd (i.elim 0 a) then 1 else 0 := by
    simp only [f, (he i z).2]
  rw [← aggregate_odd u, ← e.sum_comp f, Fintype.sum_prod_type]
  simp only [term, sum_const, card_univ, size, smul_eq_mul, ← mul_sum, aggregate_odd]
  exact Nat.mul_comm _ _

variable [Group G]

theorem cross_indicator (S : Finset G) (t : G) :
    cross S t = ∑ x, if x ∈ S ∧ x * t ∉ S then 1 else 0 := by
  simp only [cross, cuts, mem_compl, sum_boole, Nat.cast_id]
  apply congrArg Finset.card
  ext x
  simp

private theorem count_odd (u : G → ℤ) (t : G) :
    ∑ x, (if Odd (u x - u (x * t)) then 1 else 0) = 2 * cross (oddSites u) t := by
  rw [two_mul]
  conv_rhs => lhs; rw [← cross_compl]
  rw [cross_indicator, cross_indicator, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases a : Odd (u x) <;> by_cases b : Odd (u (x * t)) <;>
    simp [oddSites, Int.odd_sub, ← Int.not_odd_iff_even, a, b]

theorem odd_lag_card (U : SiteHeights G) (t : G) :
    (univ.filter (fun i => Odd (heightDifference U t i))).card =
      2 * (cross (oddSites U.1) t + cross (oddSites U.2) t) := by
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp [heightDifference, mul_add]
  exact congrArg₂ (· + ·) (count_odd U.1 t) (count_odd U.2 t)

omit [Group G] [Fintype G] in
/-- A partition into full cycles fixes the alphabet without any lag condition. -/
theorem letters_of_cycles {W : G → ℂ} {u : G → ℤ} {a : Fin 3 → ℤ}
    (h : CycleHeights p W u a) : IsRow p W := by
  intro x
  obtain ⟨e, _, he⟩ := h
  obtain ⟨⟨i, z⟩, hx⟩ := e.surjective (some x)
  have hW := (he i z).1
  rw [hx] at hW
  exact (show W x = z.val from hW).symm ▸ z.2

/-- Each directed crossing count, pooled over both rows, is a multiple of p. -/
theorem parity_dvd (pp : p.Prime) (lo : 2 < p) {P : OrderedRows G} {U : SiteHeights G}
    {a b : Fin 3 → ℤ} (l : CycleHeights p P.1 U.1 a) (r : CycleHeights p P.2 U.2 b)
    (pres : PreservesPooledLags P U) (t : G) :
    p ∣ cross (oddSites U.1) t + cross (oddSites U.2) t := by
  by_cases ht : t = 1
  · simp [ht, cross_one]
  have h := selected_lag_dvd pp (letters_of_cycles l) (letters_of_cycles r) pres ht Odd
    (by decide)
  rw [odd_lag_card, pp.dvd_mul] at h
  exact h.resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) lo)

end ConductorDescent.Interval
