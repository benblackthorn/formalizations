module

public import Cyc22PaleyBandSixParent
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

/-- All six-element subsets of the column mask. -/
@[expose] def cut (s : ColLabel) := (colMask s).powersetCard 6

theorem cut_disjoint :
    (↑(Finset.univ : Finset ColLabel) : Set ColLabel).PairwiseDisjoint cut := by
  intro r _ s _ hn
  apply Finset.disjoint_left.mpr
  intro U hr hs
  rw [cut,Finset.mem_powersetCard] at hr hs
  exact hn (cut_unique hr.2 hr.1 hs.1)

theorem cut_count (s : ColLabel) : (cut s).card = 7 := by
  rw [cut,Finset.card_powersetCard,(col_data s).1]; decide

theorem down_count : (Finset.univ.biUnion cut).card = 770 := by
  rw [Finset.card_biUnion cut_disjoint]
  simp only [cut_count,Finset.sum_const,Finset.card_univ,ColLabel,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,ZMod.card]; decide

theorem rows_count : (Finset.univ.image rowMask).card = 110 := by
  rw [Finset.card_image_of_injective _ rows_injective,Finset.card_univ]
  simp only [RowLabel,Fintype.card_prod,Fintype.card_fin,ZMod.card]

/-- Delete a column from a positive (6,7) pair, then transpose.
This restores the directed inequality in the definition of BandVisit. -/
@[expose] def children : Finset Masks :=
  shadowProduct (Finset.univ.biUnion cut) (Finset.univ.image rowMask)

theorem child_count : children.card = 84700 := by
  exact card_shadowProduct down_count rows_count

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
