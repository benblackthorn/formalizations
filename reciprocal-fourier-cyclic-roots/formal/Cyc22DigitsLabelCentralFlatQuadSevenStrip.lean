module

public import Cyc22SevenLowMoments
public import Cyc22DigitsLabelCentralFlatQuadSevenSignedThree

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

namespace Exterior

/-- The three scalar tests as functions of the first two moments of
the newly appended frequency labels. -/
abbrev ticket (Y T D J : Keys) (i : Fin 3) (z e : F) :=
  tests Y T (Low.total (J \ D) + z) (Low.total (D \ J) + z)
    (Low.second (J \ D) + e) (Low.second (D \ J) + e) i

/-- Signed evaluation of the polynomial on the fixed nodes. -/
abbrev strip (D J : Keys) (x : F) := mark D J x * Low.roots (Low.fixed D J) x

theorem left_right (D J : Keys) : Disjoint (J \ D) (D \ J) :=
  Finset.disjoint_left.mpr fun _ hs ht =>
    (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp ht).1

theorem fixed_sides (D J : Keys) : Low.fixed D J = (J \ D) ∪ (D \ J) := by
  ext v
  simp only [Low.fixed,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem root_product (D J : Keys) (x : F) :
    Low.roots (Low.fixed D J) x = Low.roots (J \ D) x * Low.roots (D \ J) x := by
  unfold Low.roots rootProduct
  rw [fixed_sides,Finset.prod_union (left_right D J)]

theorem frame_sizes {Y T D J : Keys} (f : Frame Y T D J) :
    (D \ J).card = (J \ D).card ∧ (Low.fixed D J).card = 2*(J \ D).card ∧
    (Low.nodes D J).card + (J \ D).card = 5 := by
  have h₁ := Finset.card_sdiff_add_card_inter D J
  have h₂ := Finset.card_sdiff_add_card_inter J D
  rw [Finset.inter_comm J D] at h₂
  have hd := f.d
  have hj := f.j
  rw [fixed_sides,Finset.card_union_of_disjoint (left_right _ _),Low.nodes]
  omega

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
  renaming vand → side3

theorem side3_ne {a b c : F} (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) :
    side3 a b c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h.symm) (sub_ne_zero.mpr i.symm))
    (sub_ne_zero.mpr j.symm)

theorem side3_read {a b c : F} (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) (x : F) :
    vand ![a,b,c,x] = side3 a b c * Low.roots {a,b,c} x ∧
    mass ![a,b,c,x] = Low.total {a,b,c} + x ∧
    (moments ![a,b,c,x]).q = Low.second {a,b,c} + x^2 := by
  have ha : a ∉ ({b,c} : Keys) := by simp [h,i]
  have hb : b ∉ ({c} : Keys) := by simpa using j
  simp only [vand,side3,Low.roots,rootProduct,Low.total,Low.second,mass,
    Fin.sum_univ_four,Finset.prod_insert ha,Finset.prod_insert hb,Finset.prod_singleton,
    Finset.sum_insert ha,Finset.sum_insert hb,Finset.sum_singleton]
  change (b-a)*(c-a)*(x-a)*(c-b)*(x-b)*(x-c) = _ ∧
    a+b+c+x = _ ∧ a^2+b^2+c^2+x^2 = _
  exact ⟨by ring,by ring,by ring⟩

theorem side2_read {a b : F} (h : a ≠ b) (x v : F) :
    vand ![a,b,x,v] = (b-a) * Low.roots {a,b} x * Low.roots {a,b} v * (v-x) ∧
    mass ![a,b,x,v] = Low.total {a,b} + (x+v) ∧
    (moments ![a,b,x,v]).q = Low.second {a,b} + (x^2+v^2) := by
  have ha : a ∉ ({b} : Keys) := by simpa using h
  simp only [vand,Low.roots,rootProduct,Low.total,Low.second,mass,
    Fin.sum_univ_four,Finset.prod_insert ha,Finset.prod_singleton,
    Finset.sum_insert ha,Finset.sum_singleton]
  change (b-a)*(x-a)*(v-a)*(x-b)*(v-b)*(v-x) = _ ∧
    a+b+x+v = _ ∧ a^2+b^2+x^2+v^2 = _
  exact ⟨by ring,by ring,by ring⟩

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
