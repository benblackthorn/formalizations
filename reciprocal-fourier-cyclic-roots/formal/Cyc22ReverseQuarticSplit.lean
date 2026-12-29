module

public import Cyc22ReverseQuarticRootProduct
import Mathlib.Data.Finset.Erase

/-! Unused keys, long-only keys and all four short keys form an actual partition. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {R S C D : Keys}

theorem row_split (c : Chart R S C D) :
    Disjoint (R ∪ S)ᶜ (R.erase 0) ∧ Disjoint ((R ∪ S)ᶜ ∪ R.erase 0) S ∧
      ((R ∪ S)ᶜ ∪ R.erase 0) ∪ S = Finset.univ := by
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro x h k
    exact (Finset.mem_compl.mp h) (Finset.mem_union.mpr (.inl (Finset.mem_erase.mp k).2))
  · intro x h k
    rcases Finset.mem_union.mp h with hx|hx
    · exact (Finset.mem_compl.mp hx) (Finset.mem_union.mpr (.inr k))
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hx
    have hm : x ∈ R ∩ S := Finset.mem_inter.mpr ⟨hr,k⟩
    rw [c.common, Finset.mem_singleton] at hm
    exact hne hm
  · ext x
    simp only [Finset.mem_union,Finset.mem_compl,Finset.mem_erase,Finset.mem_univ,iff_true]
    by_cases hz : x = 0
    · exact .inr (hz.symm ▸ c.both.2)
    by_cases hr : x ∈ R
    · exact .inl (.inr ⟨hz,hr⟩)
    by_cases hs : x ∈ S
    · exact .inr hs
    exact .inl (.inl (not_or.mpr ⟨hr,hs⟩))

theorem puncture_split {A B : Keys} {x : F} (hd : Disjoint A B)
    (hall : A ∪ B = Finset.univ) (hx : x ∈ B) :
    Finset.univ.erase x = A ∪ B.erase x := by
  ext z
  have h : z ∈ A ∨ z ∈ B := Finset.mem_union.mp (by rw [hall]; exact Finset.mem_univ _)
  rw [Finset.mem_erase,and_iff_left (Finset.mem_univ _),Finset.mem_union,Finset.mem_erase]
  constructor
  · intro hn
    rcases h with ha|hb
    · exact .inl ha
    exact .inr ⟨hn,hb⟩
  · rintro (ha|hb)
    · intro he
      subst z
      exact Finset.disjoint_left.mp hd ha hx
    exact hb.1

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
