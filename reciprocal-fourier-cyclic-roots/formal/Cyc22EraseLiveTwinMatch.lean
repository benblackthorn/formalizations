module

public import Cyc22EraseLiveTwinDisplay

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (width)
open Tern (Feed along Uniform)
open Deck (Suit Fields face faces repeats residue)

/-- Agreement of two pairs of suit sets after one common nonzero dilation. -/
abbrev SamePair (I H U V : Suit) : Prop :=
  ∃ r : Key, r ≠ 0 ∧ I.keys = (U.scale r).keys ∧ H.keys = (V.scale r).keys

/-- Coverage by one of the five configurations or thirteen exceptional stops. -/
abbrev Covered (t : Slot) (I H : Suit) : Prop :=
  (∃ n : Five.Index, t = pairSlot n ∧ SamePair I H (sheetI n) (sheetH n)) ∨
    ∃ j : Fin 13, t = (stop j).t ∧ SamePair I H (initialI (stop j)) (initialH (stop j))

variable {q : ℂ} {X Y : Finset G} {I H U V : Suit} {t : Slot}

theorem remap (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (slots : Fields Y I H) (same : SamePair I H U V) :
    ∃ W : Finset G, Live q X W ∧ Feed X Y X W ∧ Fields W U V := by
  obtain ⟨r,nz,e,g⟩ := same
  obtain ⟨W,hit,back,_,_,l,h,_⟩ := along hq live r 0 nz
  refine ⟨W,hit,back,?_,?_⟩
  · ext x
    erw [l,add_zero,slots.1,e,U.mul_in nz]
    exact Iff.rfl
  · ext x
    erw [h,add_zero,slots.2,g,V.mul_in nz]
    exact Iff.rfl

theorem from_match (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (sh : Shape X (table t)) (slots : Fields Y I H) (found : Covered t I H) :
    Fixed.Visit X Y := by
  rcases found with ⟨n,rfl,matchPair⟩|⟨j,rfl,matchPair⟩
  · obtain ⟨W,_,back,f⟩ := remap hq live slots matchPair
    exact back (ingested n sh f)
  · obtain ⟨W,hit,_,f⟩ := remap hq live slots matchPair
    exact (stop_at hq hit j sh f).elim

/-- Residual and uniformity test at a specified pair of affine faces. -/
abbrev checkAt (t : Slot) (i j : Fin 4) (d c : Key) : Prop :=
  let I := face i
  let H := move (face j) d c
  let u := repeats I H
  d ≠ 0 → (u=1 ∨ u=3 ∨ u=4) →
    (∀ r : Key, r ≠ 0 → residual (residue r) (table t) I H = 0) →
      (u=4 ∧ Covered t I H) ∨ ¬ Uniform (signedR (table t) I H)

/-- Full set of twin face tests with translations restricted outside the first rim. -/
abbrev All := ∀ (t : Slot) (i j : Fin 4) (d c : Key), t.1 = 0 ∨ c=0 → checkAt t i j d c

theorem cost (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (wide : width X = 5) (short : width Y = 4) (two : (Split.paired X).card = 2)
    (rest : (Split.paired Y).card=1 ∨ (Split.paired Y).card=3 ∨ (Split.paired Y).card=4)
    (check : All) : (Split.paired Y).card = 4 ∧ Fixed.Visit X Y := by
  obtain ⟨A,B,a,i,j,d,c,hit,feed,atA,atB,nz,whereC,count⟩ := orient hq live wide short two
  rw [← count] at rest
  have proof := trial hq hit atA atB (faces i)
  have matchPair := (check a i j d c whereC nz rest proof.1).resolve_right (fun no => no proof.2)
  exact ⟨count.symm.trans matchPair.1,feed (from_match hq hit atA atB matchPair.2)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
