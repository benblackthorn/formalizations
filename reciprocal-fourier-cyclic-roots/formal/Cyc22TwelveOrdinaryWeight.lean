module

public import Cyc22TwelveOrdinaryMass

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

namespace Palette

/-- The two zero sums, diagonal, and exceptional slots determine all six
    physical fibre multiplicities without evaluating the site map. -/
theorem mass_read (i : Fin 6) : mass i = weight i := by
  obtain ⟨h4,h5⟩ := exceptional
  have h := total_mass
  have d := diagonal_mass
  have l := first_mass
  have r := second_mass
  rw [sum6] at h l r
  norm_num [left,right] at l r
  fin_cases i <;> norm_num [weight] <;> omega

theorem bin_size (i : Fin 6) : (bin i).card = weight i := mass_read i

theorem two_colours {C : Finset K} (hC : C.card = 4) :
    ∃ x ∈ C, ∃ y ∈ C, shade x ≠ shade y := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < C.card by rw [hC]; decide)
  refine ⟨x,hx,?_⟩
  by_contra h
  have hsub : C ⊆ bin (shade x) := by
    intro y hy
    apply bin_mem.mpr
    by_contra he
    exact h ⟨y,hy,Ne.symm he⟩
  have le := Finset.card_le_card hsub
  rw [hC,bin_size] at le
  exact (show ∀ i : Fin 6, ¬ 4 ≤ weight i by decide) (shade x) le

theorem not_light {C : Finset K} (hC : C.card = 4)
    {i j : Fin 6} (small : weight i + weight j ≤ 3)
    (h : ∀ x ∈ C, shade x = i ∨ shade x = j) : False := by
  have sub : C ⊆ bin i ∪ bin j := by
    intro x hx
    simpa only [Finset.mem_union,bin_mem] using h x hx
  have hle := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [hC,bin_size,bin_size] at hle
  omega

end Palette

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
