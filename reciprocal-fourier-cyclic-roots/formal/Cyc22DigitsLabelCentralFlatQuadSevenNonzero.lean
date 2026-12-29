module

public import Cyc22DigitsLabelCentralFlatQuadSevenLive

import Mathlib.FieldTheory.Finite.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

/-- Four times the ordinary centered second power sum. -/
@[expose] def spread (X : Keys) : F := 4 * second X - (total X)^2

private def diff5 (x y : F) := x^4 + x^3*y + x^2*y^2 + x*y^3 + y^4

private theorem power5 {x y : F} (hxy : x ≠ y) (hx : x^5 = 1) (hy : y^5 = 1) :
    diff5 x y = 0 := by
  have h : (x-y)*diff5 x y = 0 := by
    rw [show (x-y)*diff5 x y = x^5-y^5 by unfold diff5; ring,hx,hy,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy)

private theorem fifth {a : F} (ha : a^2 ≠ 0) : (a^2)^5 = 1 := by
  have h : a ≠ 0 := by
    intro e
    apply ha
    rw [e]
    ring
  rw [← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one (p := 11) h

private theorem pair_nonzero {a b : F} (h : a^2 ≠ b^2) : a^2+b^2 ≠ 0 := by
  intro e
  have eq : a^2 = -(b^2) := by
    calc
      _ = a^2+b^2-b^2 := by ring
      _ = _ := by rw [e,zero_sub]
  have hb : b^2 ≠ 0 := fun z => h (by rw [eq,z,neg_zero])
  have ha : a^2 ≠ 0 := by rw [eq]; exact neg_ne_zero.mpr hb
  have hf := fifth ha
  rw [eq,show (-(b^2))^5 = -((b^2)^5) by ring, fifth hb] at hf
  exact (by decide : (-1:F) ≠ 1) hf

private theorem diff_triple {x y z : F} (hx : x^5 = 1) (hy : y^5 = 1)
    (hz : z^5 = 1) (hne : x*y*z ≠ 0) (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) : x+y+z ≠ 0 := by
  intro he
  have ht : z = -(x+y) := by
    calc
      _ = x+y+z-(x+y) := by ring
      _ = _ := by rw [he,zero_sub]
  have hf : diff5 x y - diff5 z y = (x-z)*(x*y*z) := by
    rw [ht]
    unfold diff5
    ring
  rw [power5 hxy hx hy,power5 hyz.symm hz hy,sub_zero] at hf
  exact mul_ne_zero (sub_ne_zero.mpr hxz) hne hf.symm

private theorem triple_nonzero {a b c : F}
    (hab : a^2 ≠ b^2) (hac : a^2 ≠ c^2) (hbc : b^2 ≠ c^2) :
    a^2+b^2+c^2 ≠ 0 := by
  by_cases ha : a^2 = 0
  · rw [ha,zero_add]
    exact pair_nonzero hbc
  by_cases hb : b^2 = 0
  · rw [hb,add_zero]
    exact pair_nonzero hac
  by_cases hc : c^2 = 0
  · rw [hc,add_zero]
    exact pair_nonzero hab
  exact diff_triple (fifth ha) (fifth hb) (fifth hc)
    (mul_ne_zero (mul_ne_zero ha hb) hc) hab hbc hac

theorem spread_nonzero {Y : Keys} (hy : Y.card = 4) : spread Y ≠ 0 := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_four.mp hy
  have ha : a ∉ ({b,c,d}:Keys) := by simp [hab,hac,had]
  have hb : b ∉ ({c,d}:Keys) := by simp [hbc,hbd]
  have hc : c ∉ ({d}:Keys) := by simpa using hcd
  let u := a+b-c-d
  let v := a-b+c-d
  let w := a-b-c+d
  have h4 : (4:F) ≠ 0 := by decide
  have huv : u^2 ≠ v^2 := by
    apply sub_ne_zero.mp
    rw [show u^2-v^2 = 4*(a-d)*(b-c) by dsimp [u,v]; ring]
    exact mul_ne_zero (mul_ne_zero h4 (sub_ne_zero.mpr had)) (sub_ne_zero.mpr hbc)
  have huw : u^2 ≠ w^2 := by
    apply sub_ne_zero.mp
    rw [show u^2-w^2 = 4*(a-c)*(b-d) by dsimp [u,w]; ring]
    exact mul_ne_zero (mul_ne_zero h4 (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbd)
  have hvw : v^2 ≠ w^2 := by
    apply sub_ne_zero.mp
    rw [show v^2-w^2 = 4*(a-b)*(c-d) by dsimp [v,w]; ring]
    exact mul_ne_zero (mul_ne_zero h4 (sub_ne_zero.mpr hab)) (sub_ne_zero.mpr hcd)
  rw [show spread {a,b,c,d} = u^2+v^2+w^2 by
    simp only [spread,total,second,Finset.sum_insert ha,Finset.sum_insert hb,
      Finset.sum_insert hc,Finset.sum_singleton,u,v,w]
    ring]
  exact triple_nonzero huv huw hvw

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
