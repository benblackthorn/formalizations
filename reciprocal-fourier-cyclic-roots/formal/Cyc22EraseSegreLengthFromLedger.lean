module

public import Cyc22EraseSegreDegreePrice
public import Cyc22EraseSegreOriginalSplit

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt

attribute [local irreducible] roster
namespace Plane.Interior.Spread.Compare
open scoped BigOperators Classical

open RF.CyclicRootRoles (Ring22 Length22)

variable {q : ℂ}

/-- Gross and loss are read on a single allowed plane. Ring22 is the
    literal product-one quotient, not its locus of geometric points. -/
theorem same_plane_price (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) :
    Module.Finite ℂ Ring22 ∧
      (Module.finrank ℂ Ring22 : ℤ) + ((roster q).card : ℤ) = -labelledEuler q := by
  obtain ⟨a,ok,split⟩ := split_exists hq rad k₀
  obtain ⟨_,_,_,_,_,_,finite,price,_⟩ := split
  refine ⟨finite,?_⟩
  rw [← Nat.cast_add,price]
  exact (gross_euler hq rad k₀ ok).2

/-- The numerical masks and transversality still need proof at this q.
    No generic simplicity or assumed length of a moving fibre enters. -/
theorem length22_of_ledger (hq : IsPrimitiveRoot q 22) (gross : SignedLedger q)
    (loss : Coverage q) (rad : Transversality q) : Length22 495304294056 := by
  have card : (roster q).card = 3968800 := loss
  have pos : 0 < (roster q).card := by rw [card]; exact Nat.zero_lt_succ _
  obtain ⟨k,hk⟩ := Finset.card_pos.mp pos
  obtain ⟨finite,price⟩ := same_plane_price hq rad ⟨k,hk⟩
  refine ⟨finite,?_⟩
  apply Nat.cast_injective (R := ℤ)
  refine (eq_sub_of_add_eq price).trans ?_
  rw [card,show -labelledEuler q = 495308262856 from gross]; norm_num

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
