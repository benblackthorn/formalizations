module

public import RFT31CompactLiteralData

public section

namespace RFT31.OriginalTernaryPremises.CompactLiteralRoster

/-- Equality of bounded literal rows from their dependent physical codes. -/
theorem row_eq_of_data {r s : Row} (hn : r.n = s.n)
    (hc : ∀ (b : Bool) (j : Fin r.n), r.code b j = s.code b (Fin.cast hn j)) :
    r = s := by
  cases r with
  | mk nr hr ur cr =>
    cases s with
    | mk ns hs us cs =>
      dsimp only at hn hc
      subst ns
      have he : cr = cs := by
        funext b j
        exact hc b j
      cases he
      rfl

end RFT31.OriginalTernaryPremises.CompactLiteralRoster
