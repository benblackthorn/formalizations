module

public import Cyc22DigitsLabelCentralFlatQuadSevenTest01
public import Cyc22DigitsLabelCentralFlatQuadSevenTest07
public import Cyc22DigitsLabelCentralFlatQuadSevenTest13
public import Cyc22DigitsLabelCentralFlatQuadSevenTest19
public import Cyc22DigitsLabelCentralFlatQuadSevenTest25
public import Cyc22DigitsLabelCentralFlatQuadSevenTest31
public import Cyc22DigitsLabelCentralFlatQuadSevenTest37

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

theorem test_all (i : Fin 41) : Fidelity (tile i) (portrait i) (modes i) ∧ Alone i := by
  fin_cases i
  · exact ⟨test01,alone01⟩
  · exact ⟨test02,alone02⟩
  · exact ⟨test03,alone03⟩
  · exact ⟨test04,alone04⟩
  · exact ⟨test05,alone05⟩
  · exact ⟨test06,alone06⟩
  · exact ⟨test07,alone07⟩
  · exact ⟨test08,alone08⟩
  · exact ⟨test09,alone09⟩
  · exact ⟨test10,alone10⟩
  · exact ⟨test11,alone11⟩
  · exact ⟨test12,alone12⟩
  · exact ⟨test13,alone13⟩
  · exact ⟨test14,alone14⟩
  · exact ⟨test15,alone15⟩
  · exact ⟨test16,alone16⟩
  · exact ⟨test17,alone17⟩
  · exact ⟨test18,alone18⟩
  · exact ⟨test19,alone19⟩
  · exact ⟨test20,alone20⟩
  · exact ⟨test21,alone21⟩
  · exact ⟨test22,alone22⟩
  · exact ⟨test23,alone23⟩
  · exact ⟨test24,alone24⟩
  · exact ⟨test25,alone25⟩
  · exact ⟨test26,alone26⟩
  · exact ⟨test27,alone27⟩
  · exact ⟨test28,alone28⟩
  · exact ⟨test29,alone29⟩
  · exact ⟨test30,alone30⟩
  · exact ⟨test31,alone31⟩
  · exact ⟨test32,alone32⟩
  · exact ⟨test33,alone33⟩
  · exact ⟨test34,alone34⟩
  · exact ⟨test35,alone35⟩
  · exact ⟨test36,alone36⟩
  · exact ⟨test37,alone37⟩
  · exact ⟨test38,alone38⟩
  · exact ⟨test39,alone39⟩
  · exact ⟨testA,aloneA⟩
  · exact ⟨testB,aloneB⟩

theorem ready_all (k : Hand) : Ready (hand k) (modes k.1) := by
  have h := (test_all k.1).1.1
  unfold hand
  split
  · exact h.flip
  exact h

theorem stamp_at (i : Fin 41) : (tile i).stamp = portrait i :=
  (test_all i).1.2

/-- The swapped test is independent of the injectivity of
the direct tag. Both are needed to decode an ordered image. -/
theorem receive {k l : Hand} (he : (hand k).stamp = (hand l).stamp) : k = l := by
  obtain ⟨i,c⟩ := k
  obtain ⟨j,d⟩ := l
  cases c <;> cases d
  · change (tile i).stamp = (tile j).stamp at he
    rw [stamp_at,stamp_at] at he
    rw [((test_all i).2 j).1 he]
  · change (tile i).stamp = (tile j).flip.stamp at he
    rw [Tile.flip_stamp,stamp_at,stamp_at] at he
    exact (((test_all i).2 j).2 he).elim
  · change (tile i).flip.stamp = (tile j).stamp at he
    rw [Tile.flip_stamp,stamp_at,stamp_at] at he
    exact (((test_all j).2 i).2 he.symm).elim
  change (tile i).flip.stamp = (tile j).flip.stamp at he
  rw [Tile.flip_stamp,Tile.flip_stamp,stamp_at,stamp_at] at he
  have hh : portrait i = portrait j :=
    Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  rw [((test_all i).2 j).1 hh]

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
