module

public import Order25FifthCensusStatement
import Order25FifthCensusCells
import Order25FifthCensusLift
import Order25UnionSeven

/-! Assemble the ordinary and extended class counts and the symmetry criterion for BH(25,5)
matrices admitting a row or column translation. -/

public section

namespace LegendrePairs.Order25.FifthCensus.Solution

open scoped Classical

open LegendrePairs.Order25.Lines.Orbit (Deck)
open Order25.RowIncidence.Physical (OnlyDeck ColumnDeck DoubleDeck UnionDeck FixedDeck seven)

/-- All class counts compare entire eligible cells. The representative
    clause uses the same physical ordinary action, not its cardinality. -/
theorem answer : claim := by
  obtain ⟨ho,hr,hc,hb,hu,hf,hw⟩ := seven
  refine ⟨?_,?_,?_,?_,?_,?_,?_,symmetric_iff⟩
  · exact by_count rowOnly (fun x : OnlyDeck => x.val.val) hu ho
      (fun x => ⟨x.val.property.1,Or.inl x.val.property.2⟩)
      (fun x => ⟨x.val.property,x.property⟩)
      (fun H h => ⟨⟨⟨H,h.1⟩,h.2⟩,rfl⟩)
  · exact by_count row (fun x : Deck => x.val) hu hr
      (fun x => ⟨x.property.1,Or.inl x.property.2⟩) (fun x => x.property)
      (fun H h => ⟨⟨H,h⟩,rfl⟩)
  · exact by_count column (fun x : ColumnDeck => x.val) hu hc
      (fun x => ⟨x.property.1,Or.inr x.property.2⟩) (fun x => x.property)
      (fun H h => ⟨⟨H,h⟩,rfl⟩)
  · exact by_count both (fun x : DoubleDeck => x.val.val) hu hb
      (fun x => ⟨x.val.property.1,Or.inl x.val.property.2⟩)
      (fun x => ⟨x.val.property,x.property⟩)
      (fun H h => ⟨⟨⟨H,h.1⟩,h.2⟩,rfl⟩)
  · exact by_count eligible (fun x : UnionDeck => x.val) hu hu
      (fun x => x.property) (fun x => x.property)
      (fun H h => ⟨⟨H,h⟩,rfl⟩)
  · exact by_count stationary (fun x : FixedDeck => x.val.val) hu hf
      (fun x => x.val.property)
      (fun x => ⟨x.val.property,x.property⟩)
      (fun H h => ⟨⟨⟨H,h.1⟩,h.2⟩,rfl⟩)
  · exact by_count eligible (fun x : UnionDeck => x.val) hw hw
      (fun x => x.property) (fun x => x.property)
      (fun H h => ⟨⟨H,h⟩,rfl⟩)

end LegendrePairs.Order25.FifthCensus.Solution
