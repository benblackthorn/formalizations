module

public import Cyc22EraseLiveBridge
public import Cyc22EraseNeighbourLines
public import Cyc22EraseSplitPure
public import Cyc22EraseSplitHole

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveBridge
open scoped BigOperators Classical

attribute [local irreducible] rankTen

variable {q : ℂ}

theorem no_singleton (hq : IsPrimitiveRoot q 22) (A V : Finset G)
    (n : Narrow q A V) (one : Split.width V = 1) : False := by
  obtain ⟨ten, mv, lt, _, _⟩ := n
  rw [ten_address hq,eleven_iff hq] at ten
  obtain ⟨ca, cv, _, rk⟩ := ten
  change A.card = 11 at ca
  change V.card = 11 at cv
  obtain ⟨h, w, line⟩ := lines_of_moves ca cv rk mv
  have mix := (Split.mixed_eleven hq ca cv line.2.1 line.2.2.2).2
  have empty : (Split.paired Aᶜ).card = 0 := by
    rw [(size_eleven ca).2.1]
    rw [one] at lt
    exact Nat.lt_one_iff.mp lt
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < V.card by rw [cv]; decide)
  have nw : w ≠ 0 := fun eq => (line.2.1 j).mpr hj (congrFun eq j)
  have pos := Split.positive (q := q) (A := A) nw line.2.1 line.2.2.2
  unfold Split.width at one
  obtain ⟨i, hi⟩ := Finset.card_pos.mp
    (show 0 < (Split.layer V (Split.smallBit V)).card by rw [one]; decide)
  have loss := Split.Disjoint.delete_one hq A V empty (size_eleven ca).1 cv mix
    (Split.smallBit V) i hi
  rw [one] at loss
  exact (Nat.not_lt_of_ge (Nat.le_of_succ_le_succ loss)) pos

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveBridge
end
