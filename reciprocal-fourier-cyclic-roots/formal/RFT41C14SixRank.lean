module

public import RFT41C14SixPivot

public section

/- Upgrade the three literal parity leaves and the large-overlap capacity case without positing
a one-loss bound. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side}

theorem exact33 (hq : IsPrimitiveRoot q 14) (r e : Bool)
    (x3 : (keys U r).card=3) (y3 : (keys U (!r)).card=3)
    (m4 : (keys V e).card=4) (n2 : (keys V (!e)).card=2)
    {b : Prop} [Decidable b] (cut : actual q (U,V) < U.card ↔ b) :
    actual q (U,V) = if b then 5 else 6 := by
  have low := lower33 hq r e x3 y3 m4 n2
  have high : actual q (U,V) ≤ V.card := by
    simpa [actual] using Matrix.rank_le_card_width (physical q U V)
  have us := glue_sum r (keys U r) (keys U (!r))
  have vs := glue_sum e (keys V e) (keys V (!e))
  rw [glue_back,x3,y3] at us
  rw [glue_back,m4,n2] at vs
  by_cases hb : b
  · rw [ite_eq_left hb]
    have lt := cut.mpr hb
    omega
  · rw [ite_eq_right hb]
    have ge := mt cut.mp hb
    omega

theorem literal_rank00 (hq : IsPrimitiveRoot q 14) (r e : Bool)
    (x3 : (keys U r).card=3) (y3 : (keys U (!r)).card=3)
    (u0 : Disjoint (keys U r) (keys U (!r)))
    (m4 : (keys V e).card=4) (n2 : (keys V (!e)).card=2)
    (v0 : Disjoint (keys V e) (keys V (!e))) :
    actual q (U,V) = 6 := by
  have six : (keys U r).card+(keys U (!r)).card=6 := by rw [x3,y3]
  have notlt := literal00 hq r e six m4 n2 u0 v0
  simpa using exact33 hq r e x3 y3 m4 n2 (b := False) (iff_false_intro notlt)

theorem literal_rank11 (hq : IsPrimitiveRoot q 14) (r e : Bool)
    (x3 : (keys U r).card=3) (y3 : (keys U (!r)).card=3)
    (u1 : (keys U r ∩ keys U (!r)).card=1)
    (m4 : (keys V e).card=4) (n2 : (keys V (!e)).card=2)
    (v1 : (keys V e ∩ keys V (!e)).card=1) :
    actual q (U,V) = 6 := by
  have six : (keys U r).card+(keys U (!r)).card=6 := by rw [x3,y3]
  have notlt := literal11 hq r e six u1 m4 n2 v1
  simpa using exact33 hq r e x3 y3 m4 n2 (b := False) (iff_false_intro notlt)

theorem literal_rank10 (hq : IsPrimitiveRoot q 14) (r e : Bool)
    (x3 : (keys U r).card=3) (y3 : (keys U (!r)).card=3)
    (u1 : (keys U r ∩ keys U (!r)).card=1)
    (m4 : (keys V e).card=4) (n2 : (keys V (!e)).card=2)
    (v0 : Disjoint (keys V e) (keys V (!e))) :
    actual q (U,V) =
      if Reflected10 (keys U r) (keys U (!r)) (keys V e) (keys V (!e)) then 5 else 6 :=
  exact33 hq r e x3 y3 m4 n2 (literal_reflect10 hq r e x3 y3 u1 m4 n2 v0)

end RF.T41.Fourteen.Rows.Six
