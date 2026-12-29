module

public import Cyc22TwelveSingleSevenSort
public import Cyc22TwelveRowFrame
import Mathlib.Data.Finset.Powerset

/-! One orientation is recovered from U alone, even when majority and minority residues overlap. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open DoubleIndex (Pairs Row pair_size fork)

variable {U : Shore}

/-- Agreement of row parity, origin and scale with the ordered pair data. -/
structure Aligned (o : Row) (r : RowFrame U) : Prop where
  side : r.e = o.1
  start : r.t = base o.2
  scale : r.w = step o.2

theorem choose_row (h9 : U.card = 9) (h7 : majority U = 7) :
    ∃ (o : Row) (r : RowFrame U), Aligned o r := by
  obtain ⟨r⟩ := row_frame h9 h7
  have hn : r.t ≠ r.t+r.w := by
    intro he
    exact r.unit (add_left_cancel (he.symm.trans (add_zero r.t).symm))
  have h2 : (keys U (opp r.e)).card = 2 :=
    Finset.card_eq_two.mpr ⟨r.t,r.t+r.w,hn,r.pair⟩
  let p : Pairs := ⟨keys U (opp r.e),
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h2⟩⟩
  let r' : RowFrame U :=
    ⟨r.e,base p,step p,step_ne p,h9,r.major,(sorted p).2⟩
  exact ⟨(r.e,p),r',rfl,rfl,rfl⟩

variable {o b : Row} {r r' : RowFrame U}

theorem opposite_keys (h : Aligned o r) : keys U (opp o.1) = o.2.val := by
  rw [← h.side, r.pair, h.start, h.scale]
  exact (sorted o.2).2.symm

theorem same_row (h : Aligned o r) (h' : Aligned b r') : o = b := by
  have he : o.1 = b.1 := by
    rcases fork b.1 o.1 with e|e
    · exact e.symm
    · have hz : (keys U b.1).card = 7 := by rw [← h'.side]; exact r'.major
      rw [e, opposite_keys h, pair_size] at hz
      omega
  refine Prod.ext he (Subtype.ext ?_)
  rw [← opposite_keys h, ← opposite_keys h', he]

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
