module

public import Cyc22RectCommon

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

variable {X Y M N : Finset Key} {L H : Shore} {l f : Bool} {q : ℂ}

/-- In particular, the numeric shape alone gives full rank here;
there is no underived nonzero minor or "live" predicate. -/
theorem aligned_rank (hq : IsPrimitiveRoot q 22)
    (lo : presents L l X Y) (hi : presents H f M N)
    (ord : Y.card≤X.card) (long : X.card≤M.card) (short : Y.card≤N.card) :
    (block q L H).rank=L.card :=
  rank_of_dead hq lo hi (fun _ _ law => aligned hq law ord long short)

/-- Sorted widths, including equality. The capacities use H.card.
Neither X∩Y nor M∩N is assumed empty. The first and second
strict alternatives have both failed, before any rank check. -/
theorem layer_rank (hq : IsPrimitiveRoot q 22)
    (lo : presents L l X Y) (hi : presents H f M N)
    (ord : Y.card≤X.card) (size : L.card≤H.card)
    (fitX : X.card + (M ∩ N).card ≤ H.card)
    (fitM : M.card + (X ∩ Y).card ≤ H.card)
    (noA : ¬(M.card<X.card ∧ (M ∩ N).card<Y.card))
    (noB : ¬(N.card<Y.card ∧ (X ∩ Y).card<N.card-(H.card-L.card))) :
    (block q L H).rank=L.card := by
  have a := (lo.split (fun _ => 0)).1
  have b := (hi.split (fun _ => 0)).1
  have rows := Finset.card_union_add_card_inter X Y
  have cols := Finset.card_union_add_card_inter M N
  by_cases width : M.card<X.card
  · have many : Y.card≤(M ∩ N).card := le_of_not_gt fun h => noA ⟨width,h⟩
    exact rank_of_dead hq lo hi (fun _ _ law => shared_tests hq law (by omega) many)
  by_cases short : Y.card≤N.card
  · exact aligned_rank hq lo hi ord (by omega) short
  have common : N.card-(H.card-L.card) ≤ (X ∩ Y).card :=
    le_of_not_gt fun h => noB ⟨by omega,h⟩
  exact rank_of_dead hq lo hi (fun _ _ law => shared_rows hq law (by omega) (by omega))

end Cyc22.Rect
