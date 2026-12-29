module

public import Cyc22PaleySevenUnique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

/-- Eight-element subsets of the encoded column mask. -/
@[expose] def children (v : ColParam) : Finset Shore := (colCode v).powersetCard 8

theorem mem_children {V : Shore} {v : ColParam} :
    V ∈ children v ↔ V ⊆ colCode v ∧ V.card = 8 := Finset.mem_powersetCard

theorem children_count (v : ColParam) : (children v).card = 45 := by
  rw [children,Finset.card_powersetCard,(col_stats v).1]; decide

theorem children_apart : (↑(Finset.univ : Finset ColParam) : Set ColParam).PairwiseDisjoint
    children := by
  intro v _ w _ hn
  apply Finset.disjoint_left.mpr
  intro V hv hw
  obtain ⟨h,hc⟩ := mem_children.mp hv
  exact hn (signed_parent (by omega) h (mem_children.mp hw).1)

theorem union_count : (Finset.univ.biUnion children).card = 990 := by
  rw [Finset.card_biUnion children_apart]
  simp only [children_count,Finset.sum_const,Finset.card_univ,ColParam,
    Fintype.card_prod,Fintype.card_bool,ZMod.card]; decide

/-- Shadow product of the encoded rows and their column children. -/
def twoShadow : Finset Masks :=
  shadowProduct (Finset.univ.image rowCode) (Finset.univ.biUnion children)

theorem twoShadow_count : twoShadow.card = 43560 := by
  exact card_shadowProduct row_count union_count

theorem mem_twoShadow (q : C22ProjectiveRoot) {U V : Shore} :
    (U,V) ∈ twoShadow ↔ V.card = 8 ∧
      ∃ W, V ⊆ W ∧ (U,W) ∈ positiveSites q 7 10 := by
  rw [twoShadow,mem_shadowProduct,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨⟨r,_,e⟩,v,_,hv⟩
    subst U
    obtain ⟨hs,hc⟩ := mem_children.mp hv
    exact ⟨hc,colCode v,hs,codes_positive q r v⟩
  · rintro ⟨hv,W,hs,hp⟩
    obtain ⟨r,v,rfl,rfl⟩ := positive_has_codes hp
    exact ⟨⟨r,Finset.mem_univ _,rfl⟩,v,Finset.mem_univ _,mem_children.mpr ⟨hs,hv⟩⟩

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
