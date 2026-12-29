module

public import RFT31EighteenDescent
import RFT31FifthFrame
import RFT31FifthSigned

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {D : Lists} {z : ℂ}

/-- Expansion uses the 17 physical arrows. No comparison between the
six extra slots and old starts is assumed, and no support guard enters. -/
theorem expand (hs : sampleGate D) (hc : compressed D) : imageGate D := by
  obtain ⟨e,he,hh⟩ := hc
  refine ⟨e ∘ block,?_,?_,?_⟩
  · intro j
    obtain ⟨k,rfl⟩ := e.surjective j
    exact ⟨pick k,congrArg e (retract k)⟩
  · exact (congrArg e role.1).trans he
  · intro i
    have h := back (admissible hs _) (pull hs i)
    exact onward (admissible hs i) h (hh (block i))

theorem finiteTable (hz : IsPrimitiveRoot z 5) (hs : sampleGate D)
    (ht : ∀ j, short (D.circle j)) :
    compressedRead D z ↔ compressed D := by
  constructor
  · rintro ⟨e,he,hh⟩
    exact ⟨e,he,fun k => (read_iff hz (shortSource hs _) (ht (e k))).mp (hh k)⟩
  · rintro ⟨e,he,hh⟩
    exact ⟨e,he,fun k => (read_iff hz (shortSource hs _) (ht (e k))).mpr (hh k)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen
