module

public import RFT31RosterKey26Statement
import RFT31RosterKey26Rows0
import RFT31RosterKey26Rows1
import RFT31RosterKey26Rows2
import RFT31RosterKey26Rows3
import RFT31FaceVocabulary

public section

namespace RFT31.OriginalTernaryPremises.LiteralRoster

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

/-- Exactly the 32 order-26 rows, including the exceptional original key 9. -/
theorem roster_is26_iff (i : Fin 155) :
    (roster i).n = 26 ↔ 29 ≤ i.val ∧ i.val < 61 := by
  revert i
  decide +kernel

theorem raw_reader (k : Fin 32) : RawReader k := by
  fin_cases k
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31

private theorem decoded_at_length {n : ℕ} [NeZero n] (r : Row) (hn : r.n = n)
    (ξ : ℂ) (b : Bool) (j : ZMod n) :
    decoded r ξ b (cast (congrArg ZMod hn.symm) j) =
      ξ ^ (r.code b (Fin.cast hn.symm ⟨j.val, j.val_lt⟩)).val := by
  cases hn
  rfl

/-- The same physical rows at the two root conventions. This is not a count
or equivalence-class match: the two decoded complex values agree at every time. -/
theorem same_physical_decode (k : Fin 32) (η : ℂ) :
    let r := roster (keyOrdinal k)
    ∃ hn : r.n = 26, ∀ (b : Bool) (j : Time),
      decoded r (η ^ 3) b (cast (congrArg ZMod hn.symm) j) =
        Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.decoded
          (key (Fin.castAdd 17 k)) η b j := by
  obtain ⟨hn, h⟩ := raw_reader k
  refine ⟨hn, fun b j => ?_⟩
  rw [decoded_at_length _ hn]
  change (η ^ 3) ^ _ = η ^ _
  rw [← pow_mul, (h b j).2]

end RFT31.OriginalTernaryPremises.LiteralRoster
