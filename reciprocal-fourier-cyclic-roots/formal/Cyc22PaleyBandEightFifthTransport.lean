module

public import Cyc22PaleyBandEightFifthSignClass
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

theorem at_move (S : Keys) (z x : F) : x ∈ move z S ↔ x-z ∈ S := by
  rw [move,Finset.mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rwa [show z+t-z = t by ring]
  · exact fun ht => ⟨x-z,ht,by ring⟩

theorem SignPair.transport {H N : Keys} {y e : F} (t : SignPair H N y e) (z : F) :
    SignPair (move z H) (move z N) (z+y) e := by
  refine ⟨(at_move _ _ _).mpr (by rw [show z+y-z=y by ring]; exact t.1),t.2.1,?_,?_⟩
  · intro x hx
    have hh : x-z ∈ (H ∪ N)ᶜ := by
      rw [Finset.mem_compl,Finset.mem_union,at_move,at_move] at hx
      rwa [Finset.mem_compl,Finset.mem_union]
    rw [show x-(z+y)=x-z-y by ring]
    exact t.2.2.1 _ hh
  · intro x hx
    rw [show x-(z+y)=x-z-y by ring]
    exact t.2.2.2 _ ((at_move _ _ _).mp hx)

/-- An original same-root circuit with nonzero row sum forces a deleted
fifth-power level on K, and complete plus / contained minus levels with
one distinguished common centre lying in the actual column holes. -/
theorem necessary {K H N : Keys} {q : C22ProjectiveRoot}
    (s : Sides K H N) (g : Circuit q K H N) (hK : (∑ k ∈ K, k) ≠ 0) :
    Punctured K (-(∑ k ∈ K, k)) ∧ ∃ y e : F, SignPair H N y e := by
  obtain ⟨z,h,n,hs,rfl,rfl,hS,hg⟩ := normalize s g
  obtain ⟨hp,h₀,h₁⟩ := row_cut hS hg hs hK
  obtain ⟨y,e,t⟩ := center_sign hs hS.apart h₀ h₁
  exact ⟨hp,z+y,e,t.transport z⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
