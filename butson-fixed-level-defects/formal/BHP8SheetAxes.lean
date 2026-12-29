module

public import BHP8SheetProjection
public import BHP8AxisAction

public section

/- Each side is checked against the same three maps R,W,J.
   The sign of A,D is chosen by the caller before checking the rows. -/
namespace Butson.EightMoment.Exact
open Butson.EightMoment.Rotation (Gram Action)

/-- Exact projected-axis identities over rational eighth-root expressions. -/
structure CheckedGram (a : Coeff) (K R W J : Sheet) : Prop where
  /-- The first-axis matrix is a rank-three orthogonal projection. -/
  pole : CheckedProjection R 3
  /-- The enclosing projection fixes the first axis. -/
  kr : EqualRows (product K R) R
  /-- The enclosing projection fixes the image of the second-axis map. -/
  kw : EqualRows (product K W) W
  /-- The enclosing projection fixes the transverse image. -/
  kj : EqualRows (product K J) J
  /-- Projection of the second axis onto the first gives the specified inner product factor. -/
  rw' : EqualRows (product R W) (scaleBy a.dot R)
  /-- The second-axis Gram matrix equals the first-axis projection. -/
  ww : EqualRows (product (adj W) W) R
  /-- The transverse image is perpendicular to the first axis. -/
  rj : EqualRows (product R J) nullSheet
  /-- The transverse image is perpendicular to the transported second axis. -/
  wj : EqualRows (product (adj W) J) nullSheet
  /-- The transverse Gram matrix is the first-axis projection scaled by the volume coefficient. -/
  jj : EqualRows (product (adj J) J) (scaleBy a.volume R)

/-- Exact formulas for both generator actions on the oblique frame. -/
structure CheckedAction (a : Coeff) (A D R W J : Sheet) : Prop where
  /-- The first generator fixes the first axis after denominators are cleared. -/
  ar : EqualRows (product A R) R
  /-- The first generator sends the second axis to a combination with positive transverse term. -/
  aw : EqualRows (product A W)
    (combine (combine (scaleBy a.cos W) (scaleBy a.skew R)) J)
  /-- Its transverse image uses the first-axis projection of the second axis minus that axis. -/
  aj : EqualRows (product A J)
    (combine (scaleBy a.cos J) (scaleBy a.sineSq (difference (scaleBy a.dot R) W)))
  /-- The second generator fixes the second axis after denominators are cleared. -/
  dw : EqualRows (product D W) W
  /-- The second generator sends the first axis to a combination with negative transverse term. -/
  dr : EqualRows (product D R)
    (difference (combine (scaleBy a.cos R) (scaleBy a.skew W)) J)
  /-- Its transverse image uses the part of the first axis perpendicular to the second. -/
  dj : EqualRows (product D J)
    (combine (scaleBy a.cos J) (scaleBy a.sineSq (difference R (scaleBy a.dot W))))

variable {a : Coeff} {c t : ℂ} {K R W J A D : Sheet}

theorem gram_of_rows (v : Values a c t) (p : CheckedProjection K 9)
    (h : CheckedGram a K R W J) :
    Gram (unpack (root 8) K) (unpack (root 8) R) (unpack (root 8) W)
      (unpack (root 8) J) c t := by
  refine ⟨project p,project h.pole,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact read_multiply fourth K R R h.kr
  · exact read_multiply fourth K W W h.kw
  · exact read_multiply fourth K J J h.kj
  · simpa only [scale_eq,v.dot] using read_multiply fourth R W _ h.rw'
  · simpa only [unpack_adj fourth unit_norm] using read_multiply fourth (adj W) W R h.ww
  · simpa only [unpack_null] using read_multiply fourth R J nullSheet h.rj
  · simpa only [unpack_adj fourth unit_norm,unpack_null] using
      read_multiply fourth (adj W) J nullSheet h.wj
  · simpa only [unpack_adj fourth unit_norm,scale_eq,v.volume] using
      read_multiply fourth (adj J) J _ h.jj

theorem action_of_rows (v : Values a c t) (h : CheckedAction a A D R W J) :
    Action (unpack (root 8) A) (unpack (root 8) D) (unpack (root 8) R)
      (unpack (root 8) W) (unpack (root 8) J) c t := by
  refine ⟨read_multiply fourth A R R h.ar,?_,?_,read_multiply fourth D W W h.dw,?_,?_⟩
  · simpa only [unpack_combine,scale_eq,v.cos,v.skew] using read_multiply fourth A W _ h.aw
  · simpa only [unpack_combine,scale_eq,difference_eq,v.cos,v.sineSq,v.dot] using
      read_multiply fourth A J _ h.aj
  · simpa only [difference_eq,unpack_combine,scale_eq,v.cos,v.skew] using
      read_multiply fourth D R _ h.dr
  · simpa only [unpack_combine,scale_eq,difference_eq,v.cos,v.sineSq,v.dot] using
      read_multiply fourth D J _ h.dj

end Butson.EightMoment.Exact
