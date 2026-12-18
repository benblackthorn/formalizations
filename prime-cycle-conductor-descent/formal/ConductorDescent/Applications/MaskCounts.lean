module

public import ConductorDescent.Statements.ResidueWords
import ConductorDescent.Applications.ModularTests

/-!
# Sizes of the remaining masks at order twenty-nine

In a normalized row each nonzero residue has five equally frequent exponent
lifts. The added occurrence of one affects only the zero residue.
-/

public section

namespace ConductorDescent

/-- On a normalized row of 25th roots every nonzero mask has size divisible by five. -/
theorem five_dvd_mask_size {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 25)
    {A : CyclicTime 29 → ℂ} {u : ResidueWord} (hs : rowSum A = -1)
    (hu : IsResidueWord ξ A u) {d : ZMod 5} (hd : d ≠ 0) :
    5 ∣ (residueMask u d).card := by
  obtain ⟨e, he⟩ := hu
  have h := modular_row (n := 0) hξ hs (fun x => (e x).val) (fun x => (he x).1)
  have hv : u = fun x => ((e x).val : ZMod 5) := funext fun x => (he x).2
  rw [hv]
  exact h.five_dvd hd

private theorem mask_pos {u : ResidueWord} {d : ZMod 5} (hd : d ∈ occupiedResidues u) :
    0 < (residueMask u d).card := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩

private theorem four_sizes {u : ResidueWord} (ho : occupiedResidues u = {0, 1, 2, 3}) :
    (residueMask u 0).card + (residueMask u 1).card +
      (residueMask u 2).card + (residueMask u 3).card = 29 := by
  have hmap : Set.MapsTo u ↑(Finset.univ : Finset (CyclicTime 29))
      ↑(occupiedResidues u) :=
    fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have ht := Finset.card_eq_sum_card_fiberwise hmap
  change (Finset.univ : Finset (CyclicTime 29)).card =
    ∑ d ∈ occupiedResidues u, (residueMask u d).card at ht
  rw [ho, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at ht
  simp only [Finset.card_univ, CyclicTime, Fintype.card_multiplicative, ZMod.card] at ht
  omega

private theorem four_counts {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 25)
    {A : CyclicTime 29 → ℂ} {u : ResidueWord} (hs : rowSum A = -1)
    (hu : IsResidueWord ξ A u) (ho : occupiedResidues u = {0, 1, 2, 3}) :
    5 ∣ (residueMask u 2).card ∧ 5 ∣ (residueMask u 3).card ∧
    0 < (residueMask u 2).card ∧ 0 < (residueMask u 3).card ∧
    (residueMask u 0).card + (residueMask u 1).card +
      (residueMask u 2).card + (residueMask u 3).card = 29 := by
  have h₂ := five_dvd_mask_size hξ hs hu (d := 2) (by decide)
  have h₃ := five_dvd_mask_size hξ hs hu (d := 3) (by decide)
  have hp := mask_pos (u := u) (d := 2) (by rw [ho]; decide)
  have hq := mask_pos (u := u) (d := 3) (by rw [ho]; decide)
  have ht := four_sizes ho
  exact ⟨h₂, h₃, hp, hq, ht⟩

/-- Removing the four zero sites and the five one sites leaves twenty sites
for two nonempty masks of sizes divisible by five. -/
theorem remaining_mask_sizes :
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 25 → ∀ (A : CyclicTime 29 → ℂ) (u : ResidueWord),
    rowSum A = -1 → IsResidueWord ξ A u → occupiedResidues u = {0, 1, 2, 3} →
    (residueMask u 0).card = 4 → (residueMask u 1).card = 5 →
    let m := (residueMask u 2).card
    let n := (residueMask u 3).card
    m + n = 20 ∧ 0 < m ∧ 5 ∣ m ∧ 0 < n ∧ 5 ∣ n ∧ (m = 5 ∨ m = 10 ∨ m = 15) := by
  intro ξ hξ A u hs hu ho h₀ h₁
  obtain ⟨h₂, h₃, hp, hq, ht⟩ := four_counts hξ hs hu ho
  dsimp
  omega

/-- A fourteen-site zero mask and a five-site one mask leave two five-site masks. -/
theorem right_mask_sizes {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 25)
    {A : CyclicTime 29 → ℂ} {u : ResidueWord} (hs : rowSum A = -1)
    (hu : IsResidueWord ξ A u) (ho : occupiedResidues u = {0, 1, 2, 3})
    (h₀ : (residueMask u 0).card = 14) (h₁ : (residueMask u 1).card = 5) :
    (residueMask u 2).card = 5 ∧ (residueMask u 3).card = 5 := by
  obtain ⟨h₂, h₃, hp, hq, ht⟩ := four_counts hξ hs hu ho
  omega

end ConductorDescent
