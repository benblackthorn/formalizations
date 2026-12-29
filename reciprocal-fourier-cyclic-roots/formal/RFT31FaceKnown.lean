module

public import RFT31FaceSets
import RFT31NamedResult
import RFT31WholeResult
import RFT31T39Readback
import RFT31CyclicFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase
open Mod60 Action.Eighteen TorsionPoint

open NamedNine NinthFibre

theorem throughFortyFour : ternaryClause := Ternary.all_ternary.1

/-- The old energy uses the given ninth-root word before dephasing.
Transport it to the physical normalized reciprocal product. -/
theorem labelledWeight {ξ ω : ℂ} (hξ : IsPrimitiveRoot ξ 9)
    (hw : IsPrimitiveRoot ω 26) (v : Word) :
    RigidTrace.energy v ξ ω = weights ω (row v ξ) := by
  funext k
  exact (T39Graph.readback v hξ hw k).symm.trans
    (profile_transform hw (row v ξ) k).symm

theorem knownNinth : ninthClause := by
  refine ⟨finiteNamedNinth.2.1,finiteNamedNinth.2.2.1,?_⟩
  intro k y hy ξ hξ
  obtain ⟨ha,hf⟩ := byKey k y hy
  constructor
  · intro b
    obtain ⟨h0,hm,ht⟩ := ha b ξ hξ
    change row (y b) ξ 0 = 1 ∧ row (y (!b)) ξ ∈ candidates (row (y b) ξ) ∧
      (candidates (row (y b) ξ)).Finite
    rw [exactCandidates hm.1.2.1]
    exact ⟨h0,hm,ht⟩
  · intro hk ω hw
    have hn : k.val ≠ 9 := by omega
    apply fullRead
    intro b
    obtain ⟨h0,_,hm,hs,he,hz,ht⟩ := hf hn y (readerRefl y) b ξ ω hξ hw
    rw [labelledWeight hξ hw] at hs he
    exact ⟨h0,hm.1,hs,he,hz,ht⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed
