module

public import Cyc22BalancedRecovery
public import Mathlib.Data.Finset.Prod

/-!
# The parameter pairs are counted before any assertion of rank loss
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Balanced

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- A code is ordered as (row center, row scale, column center, column
scale, majority column parity). The two scales are independent. -/
abbrev Code := F × F × F × F × Fin 2

/-- Nonzero residues used for the balanced scales. -/
@[expose] def nonzero : Finset F := Finset.univ.erase 0

/-- Allowed translations and nonzero scales for balanced masks. -/
@[expose] def codes : Finset Code :=
  Finset.univ ×ˢ (nonzero ×ˢ (Finset.univ ×ˢ (nonzero ×ˢ Finset.univ)))

theorem in_codes {y k z l : F} {ε : Fin 2} :
    (y,k,z,l,ε) ∈ codes ↔ k ≠ 0 ∧ l ≠ 0 := by
  simp [codes, nonzero]

theorem codes_count : codes.card = 24200 := by
  have hn : nonzero.card = 10 := by
    rw [nonzero, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  simp only [codes, Finset.card_product, hn, Finset.card_univ, ZMod.card, Fintype.card_fin]

/-- Work with the original masks rather than an orbit quotient. -/
@[expose] noncomputable def realize (p : Code) : Masks :=
  (rows p.1 p.2.1, cols p.2.2.1 p.2.2.2.1 p.2.2.2.2)

theorem realize_injective : Set.InjOn realize (↑codes : Set Code) := by
  rintro ⟨y,k,z,l,ε⟩ hp ⟨y',k',z',l',ε'⟩ hp' he
  obtain ⟨hk,hl⟩ := in_codes.mp hp
  obtain ⟨hk',hl'⟩ := in_codes.mp hp'
  change (rows y k, cols z l ε) = (rows y' k', cols z' l' ε') at he
  obtain ⟨hr,hc⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl⟩ := recover_rows hk hk' hr
  obtain ⟨rfl,rfl,rfl⟩ := recover_cols hl hl' hc
  rfl

theorem image_count : (codes.image realize).card = 24200 := by
  rw [Finset.card_image_iff.mpr realize_injective, codes_count]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Balanced
end
