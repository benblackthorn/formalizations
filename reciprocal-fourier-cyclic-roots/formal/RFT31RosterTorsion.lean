module

public import RFT31RosterStatement
public import RFT31FurtherTorsion
public import RFT31MotionMate
public import RFT31MotionTurn
public import RFT31NormalizeWitness

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {D : Lists} {ω t : ℂ}

theorem torsionStarts (hs : sampleGate D) (i : Origin)
    (ht : IsOfFinOrder t) : torsionEnds (supplied D i t) := by
  cases i with
  | inl k =>
    intro b
    obtain ⟨h0,hf,hm,_,ht'⟩ := byTorsion hs.1 ht k b
    exact ⟨h0,hf,hm,ht'⟩
  | inr j => exact Further.everyTorsion (hs.2 j) ht

/-- No grouped guard enters the torsion-only branch. -/
theorem torsionAfterMap (hs : sampleGate D) (hi : imageGate D) :
    allTorsion D := by
  refine ⟨fun i _ ht => torsionStarts hs i ht,?_⟩
  intro j t ht
  obtain ⟨f,hf,_,hh⟩ := hi
  obtain ⟨i,rfl⟩ := hf j
  obtain ⟨p,hp⟩ := hh i
  obtain ⟨g,hg⟩ := hp t (torsionNorm ht)
  rw [hg]
  exact movedTorsion g (torsionStarts hs i (turnTorsion p ht))

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster
