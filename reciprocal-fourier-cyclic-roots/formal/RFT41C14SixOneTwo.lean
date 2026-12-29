module

public import RFT41C14SixTwelveBack

public section

/- Two labelled triples vs four and two. Ordered bits, no quotient by swapping the tied input
bits. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side}

theorem literal_rank12 (hq : IsPrimitiveRoot q 14) (r e : Bool)
    (x3 : (keys U r).card=3) (y3 : (keys U (!r)).card=3)
    (u1 : (keys U r ∩ keys U (!r)).card=1)
    (m4 : (keys V e).card=4) (n2 : (keys V (!e)).card=2)
    (v2 : (keys V e ∩ keys V (!e)).card=2) :
    actual q (U,V) =
      if Shape12 (keys U r) (keys U (!r)) (keys V e) (keys V (!e)) then 5 else 6 :=
  exact33 hq r e x3 y3 m4 n2
    ((oriented hq r e).trans (shape12_iff hq x3 y3 u1 m4 n2 v2))

end RF.T41.Fourteen.Rows.Six
