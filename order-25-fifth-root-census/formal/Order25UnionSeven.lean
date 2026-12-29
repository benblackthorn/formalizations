module

public import Order25UnionDomains
import Order25UnionSize
import Order25LinesPhysicalCount
import Order25LinesBothIndex

/-! Compute the ordinary, two-sided and transpose-fixed class counts for the union. -/

public section

namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines.Orbit (row_arm_count)
open LegendrePairs.Order25.Lines.Orbit.Compare (both_card)
open LegendrePairs.Order25.Lines (PhysicalOrd RowArm)
open LegendrePairs.Order25.Lines.Orbit (Deck Classes tag tag_eq)

theorem only_classes :
    Counted PhysicalOrd (fun H : OnlyDeck => H.val.val) 278505 :=
  restrict_count (fun H : Deck => H.val) tag represented tag_eq
    (fun H => ¬ RowArm (flip H.val)) (fun c => ¬ Both c)
    (fun H => not_congr (both_tag H).symm) total_lone

theorem both_classes :
    Counted PhysicalOrd (fun H : DoubleDeck => H.val.val) 5536 :=
  restrict_count (fun H : Deck => H.val) tag represented tag_eq
    (fun H => RowArm (flip H.val)) Both (fun H => (both_tag H).symm) both_card

theorem fixed_classes :
    Counted PhysicalOrd (fun H : FixedDeck => H.val.val) 820 :=
  restrict_count (fun H : UnionDeck => H.val) code onto code_eq
    (fun H => PhysicalOrd (flip H.val) H.val) (fun x => rotate x = x)
    (fun H => (fixed_code H).symm) total_fixed

/-- Ordinary equivalence in the first six slots; in the seventh, also
allow transposition. No census or class cardinal is a parameter. -/
theorem seven :
    Counted PhysicalOrd (fun H : OnlyDeck => H.val.val) 278505 ∧
    Counted PhysicalOrd (fun H : Deck => H.val) 284041 ∧
    Counted PhysicalOrd (fun H : ColumnDeck => H.val) 284041 ∧
    Counted PhysicalOrd (fun H : DoubleDeck => H.val.val) 5536 ∧
    Counted PhysicalOrd (fun H : UnionDeck => H.val) 562546 ∧
    Counted PhysicalOrd (fun H : FixedDeck => H.val.val) 820 ∧
    Counted Enlarged (fun H : UnionDeck => H.val) 281683 :=
  ⟨only_classes,
   ⟨Classes,tag,represented,tag_eq,by simpa only [Nat.card_eq_fintype_card] using row_arm_count⟩,
   ⟨Classes,colTag,col_onto,col_eq,by simpa only [Nat.card_eq_fintype_card] using row_arm_count⟩,
   both_classes,
   ⟨OrdCode,code,onto,code_eq,total_union⟩,
   fixed_classes,
   ⟨Wide serial,merged serial,merged_onto serial,merged_eq serial serial_injective,total_wide⟩⟩

end Order25.RowIncidence.Physical
