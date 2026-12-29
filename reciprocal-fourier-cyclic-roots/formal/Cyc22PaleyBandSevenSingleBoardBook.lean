module

public import Cyc22PaleyBandSevenSingleBoardStraight
public import Cyc22PaleyBandSevenSingleBoardGap
public import Cyc22PaleyBandSevenSingleBoardFifth
public import Cyc22PaleyBandSevenSingleBoardSixth

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Board

/-- Listed seven-bit choices selected by the parity frame kind. -/
@[expose] def book : Parity.Kind → Finset Bits
  | .straight => bookStraight
  | .gap => bookGap
  | .fifth => bookFifth
  | .sixth => bookSixth

theorem book_iff {t : Parity.Kind} {m : Bits} : m ∈ book t ↔ Paid t m := by
  cases t
  · exact ⟨straight_sound,cover_straight⟩
  · exact ⟨gap_sound,cover_gap⟩
  · exact ⟨fifth_sound,cover_fifth⟩
  · exact ⟨sixth_sound,cover_sixth⟩

theorem book_card (t : Parity.Kind) : (book t).card = if t = .gap then 9 else 4 := by
  cases t
  · exact straight_number
  · exact gap_number
  · exact fifth_number
  · exact sixth_number

/-- Assignment to the independent coordinates of each book, in
exactly the order of its two rows of weights. -/
@[expose] def positions : Parity.Kind → Cells ℕ
  | .straight => ⟨4,10,7,5,8,6,9⟩
  | .gap => ⟨2,6,9,5,10,7,8⟩
  | .fifth => ⟨4,7,8,6,9,3,10⟩
  | .sixth => ⟨3,10,4,7,8,9,5⟩

/-- Apply a function separately to each of the seven board entries. -/
@[expose] def slide {R S : Type} (p : Cells R) (f : R → S) : Cells S :=
  ⟨f p.a,f p.b,f p.c,f p.d,f p.e,f p.f,f p.g⟩

theorem slide_twice {R S T : Type} (p : Cells R) (f : R → S) (g : S → T) :
    slide (slide p f) g = slide p (fun x => g (f x)) := rfl

theorem positioned (t : Parity.Kind) :
    slide (positions t) (fun n => (tape t n).1) = constants t ∧
    slide (positions t) (fun n => (tape t n).2) = slopes t := by
  cases t <;> exact ⟨rfl,rfl⟩

end Board

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
