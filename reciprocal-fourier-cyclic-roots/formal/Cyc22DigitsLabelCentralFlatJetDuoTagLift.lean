module

public import Cyc22DigitsLabelCentralFlatJetDuoShiftTags

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

theorem pair_by_squares (hs : u+v = h+k) (hq : u^2+v^2 = h^2+k^2) :
    ({u,v} : Keys) = {h,k} := by
  apply pair_set hs
  apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
  calc
    _ = 2+(u+v)^2-(u^2+v^2) := by unfold coeff; ring
    _ = _ := by rw [hs,hq]; unfold coeff; ring

variable {x z U V r a d : F}

/-- Equality of the two sets of three moments and the two
marked-pair sums and square sums recovers the actual sites. -/
theorem tag_lift (hx : TagData X x z U V r a d) (hz : TagData Z x z U V r a d) :
    Same X Z := by
  obtain ⟨⟨hy,ht⟩,⟨h₁,h₂,h₃,h₄⟩,ha,hb,hc,hd,hn⟩ := hx
  obtain ⟨⟨ey,et⟩,⟨e₁,e₂,e₃,e₄⟩,ea,eb,ec,ed,en⟩ := hz
  exact ⟨recover_sites (hy.trans ey.symm) (h₁.trans e₁.symm) (h₃.trans e₃.symm),
    recover_sites (ht.trans et.symm) (h₂.trans e₂.symm) (h₄.trans e₄.symm),
    pair_by_squares (ha.trans ea.symm) (hc.trans ec.symm),
    pair_by_squares (hb.trans eb.symm) (hd.trans ed.symm),hn.trans en.symm⟩

theorem tag_negate (hx : TagData X x z U V r a d) :
    TagData (X.travel 0 1 0 (-1)) x z U V (-r) a d := by
  have hN : changeKeys 0 (-1) shiftNeg = shiftNeg := by decide
  have he (y : Labels) : changeThree 0 1 y = y := by funext i; simp [changeThree,changeKey]
  obtain ⟨hu,hw,hs,hg,hq,hp,hn⟩ := hx
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [UnitMeans,travel,he] using hu
  · simpa only [RowLabel,travel,he] using hw
  · rw [sums_top,hs]; ring
  · rw [sums_gap,hg]; ring
  · simp only [topTwo,changeKey,zero_add,neg_one_mul,neg_sq]
    exact hq
  · simp only [gapTwo,changeKey,zero_add,neg_one_mul,neg_sq]
    exact hp
  · change changeKeys 0 (-1) X.N = shiftNeg
    rw [hn,hN]

theorem tag_orbit (hx : TagData X x z U V r a d)
    (hz : TagData Z x z U V Z.gapSum a d) (hs : Z.gapSum^2 = r^2) :
    Covered Z X := by
  have he : (Z.gapSum-r)*(Z.gapSum+r) = 0 := by
    rw [show (Z.gapSum-r)*(Z.gapSum+r) = Z.gapSum^2-r^2 by ring,hs,sub_self]
  rcases mul_eq_zero.mp he with h|h
  · rw [sub_eq_zero.mp h] at hz
    exact (tag_lift hz hx).cover
  rw [eq_neg_of_add_eq_zero_left h] at hz
  exact (tag_lift hz (tag_negate hx)).cover.trans
    (travel_covers _ 0 one_ne_zero 0 (by decide))

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
