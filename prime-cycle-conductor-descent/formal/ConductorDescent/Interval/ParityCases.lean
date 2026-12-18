module

public import ConductorDescent.Interval.ParityCuts
import ConductorDescent.Interval.CrossTotals

/-!
# The remaining parity splits

List the possibilities for odd-slot counts in ascending order. This
uses only the crossing bounds and totals, before any spectral restriction.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {P : OrderedRows G} {U : SiteHeights G} {a b : Fin 3 → ℤ}

private theorem both_even {a : Fin 3 → ℤ} (h : (oddSites a).card = 0) :
    ∀ i, (2 : ℤ) ∣ a i := by
  intro i
  apply even_iff_two_dvd.mp
  apply Int.not_odd_iff_even.mp
  exact fun odd => by
    have mem : i ∈ oddSites a := mem_filter.mpr ⟨mem_univ _, odd⟩
    rw [card_eq_zero.mp h] at mem
    exact notMem_empty _ mem

/-- The elementary parity alternatives after ordering the two rows. -/
theorem parity_cases (pp : p.Prime) (lo : 3 ≤ p)
    (n : Fintype.card G = 4 * p - 1)
    (left : CycleHeights p P.1 U.1 a) (right : CycleHeights p P.2 U.2 b)
    (nonzero : ¬ ((∀ i, (2 : ℤ) ∣ a i) ∧ (∀ i, (2 : ℤ) ∣ b i)))
    (pres : PreservesPooledLags P U) (order : (oddSites a).card ≤ (oddSites b).card) :
    let x := (oddSites a).card
    let y := (oddSites b).card
    (x = 0 ∧ y = 2) ∨ (x = 1 ∧ (y = 1 ∨ y = 2)) ∨
      (x = 2 ∧ (y = 2 ∨ y = 3)) := by
  have dvd := parity_dvd pp lo left right pres
  have A := odd_card pp.pos left
  have B := odd_card pp.pos right
  have width : (oddSites b).card ≤ 3 := by
    simpa using card_le_univ (oddSites b)
  have pos : 0 < (oddSites b).card := by
    by_contra! h
    exact nonzero ⟨both_even (by omega), both_even (by omega)⟩
  have first (z : (oddSites a).card = 0) (no : (oddSites b).card ≠ 2) : False := by
    apply one_row_even pp.two_le n _ _ dvd
    · rw [A, z, zero_mul]
    · rcases show (oddSites b).card = 1 ∨ (oddSites b).card = 3 by omega with eq | eq
      · exact .inl (by rw [B, eq, one_mul])
      · exact .inr (by rw [B, eq])
  have last (z : (oddSites b).card = 3)
      (no : (oddSites a).card = 1 ∨ (oddSites a).card = 3) : False := by
    apply both_large lo n _ (by rw [B, z]) dvd
    rcases no with eq | eq
    · exact .inl (by rw [A, eq, one_mul])
    · exact .inr (by rw [A, eq])
  dsimp only
  by_cases x0 : (oddSites a).card = 0
  · exact .inl ⟨x0, Classical.byContradiction (first x0)⟩
  by_cases x2 : (oddSites a).card = 2
  · exact .inr (.inr ⟨x2, by omega⟩)
  have y : (oddSites b).card ≠ 3 := fun z => last z (by omega)
  omega

end ConductorDescent.Interval
