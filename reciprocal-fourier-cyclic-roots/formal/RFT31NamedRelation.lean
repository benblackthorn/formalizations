module

public import RFT31NamedStatement
import RFT31EligibleRoot
import RFT31NineCompose
import RFT31NineReverse
import RFT31NineRotations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine

theorem readerRefl (x : Pair) : ReaderSame x x :=
  (rotations x x).mpr (same_refl x)

theorem readerSymm {x y : Pair} (h : ReaderSame x y) : ReaderSame y x :=
  (rotations y x).mpr (same_symm ((rotations x y).mp h))

theorem readerTrans {x y z : Pair} (h : ReaderSame x y) (g : ReaderSame y z) :
    ReaderSame x z :=
  (rotations x z).mpr (same_trans ((rotations x y).mp h) ((rotations y z).mp g))

theorem firstRead (k : Index) : ReaderSame (entry (firstInput k)) (key k) :=
  (all_listed_sources.2.1 _ _).mpr (all_listed_sources.1.2.1 k)

theorem keySeparation (i j : Index) : ReaderSame (key i) (key j) ↔ i = j := by
  constructor
  · intro h
    have hi := (all_listed_sources.2.1 _ _).mp (readerTrans (firstRead i) h)
    exact (all_listed_sources.1.2.1 i).symm.trans hi
  · rintro rfl
    exact readerRefl _

theorem namedExists (x : ListedItem) : ∃ k : Index, ReaderSame (key k) x.val := by
  obtain ⟨r, hr⟩ := x.property
  have h := (all_listed_sources.2.1 r (index r)).mpr rfl
  exact ⟨index r, readerTrans (readerSymm h) hr⟩

theorem namedUnique {y : Pair} {i j : Index}
    (hi : ReaderSame (key i) y) (hj : ReaderSame (key j) y) : i = j :=
  (keySeparation i j).mp (readerTrans hi (readerSymm hj))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine
