module

public import RFT31FaceVocabulary
public import RFT31FaceStatement
import RFT31NormalizeLaw

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint

/-- The arbitrary torsion row is automatically a unit row.
The given row's norm condition comes from the actual paired witness. -/
theorem exactCandidates {v : Row} (hv : unitRow v) :
    candidates v = torsionMates v := by
  ext x
  constructor
  · rintro ⟨h0,hx,hp⟩
    exact ⟨⟨h0,hv,fun j => torsionNorm (hx j),hp⟩,hx⟩
  · rintro ⟨⟨h0,_,_,hp⟩,hx⟩
    exact ⟨h0,hx,hp⟩

theorem fixedRead {X : Point} (h : torsionEnds X) : fixedRows X := by
  intro b
  obtain ⟨h0,_,hm,hf⟩ := h b
  rw [exactCandidates hm.1.2.1]
  exact ⟨h0,hm,hf⟩

theorem fullRead {X : Point} {ω : ℂ} (h : fullEnds ω X) : schemes ω X := by
  intro b
  obtain ⟨h0,hm,hf,he,hs,ht⟩ := h b
  exact ⟨h0,hm,hf,he,hs,by rw [exactCandidates hm.2.1]; exact ht⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
