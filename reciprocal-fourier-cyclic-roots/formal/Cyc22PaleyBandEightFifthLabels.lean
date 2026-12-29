module

public import Cyc22PaleyBandEightFifthSigns
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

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

variable {q : C22ProjectiveRoot} {K H N L I J : Keys}
  {U V : Shore} {y z : F} {b c d e : Bool}

theorem names_inj (h : Sides K H N) (h' : Sides L I J)
    (he : labels y b c K H N = labels z d e L I J) :
    y = z ∧ b = d ∧ c = e ∧ K = L ∧ H = I ∧ N = J := by
  have hu := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  unfold labels at hu hv
  dsimp only at hu hv
  obtain ⟨hb,hk,hy⟩ := place_unique
    (by rw [(h.row y).1,Finset.card_singleton]; decide)
    (by rw [(h'.row z).1,Finset.card_singleton]; decide) hu
  obtain ⟨hc,hh,hn⟩ := place_unique
    (by rw [h.column.1,h.minus]; decide)
    (by rw [h'.column.1,h'.minus]; decide) hv
  have hy' : y = z := Finset.singleton_inj.mp hy
  subst z
  subst J
  refine ⟨rfl,hb,hc,?_,?_,rfl⟩
  · have hk' := congrArg (fun S : Keys => reflectKeys y (Sᶜ)) hk
    simpa only [compl_compl,reflect_twice] using hk'
  · have ih := congrArg (fun S : Keys => (S ∪ N)ᶜ) hh
    simpa only [omitted h.apart,omitted h'.apart] using ih

theorem entered {T : Masks} :
    T ∈ direct q ↔ ∃ y b c K H N, T = labels y b c K H N ∧
      Sides K H N ∧ Circuit q K H N := by
  constructor
  · rcases T with ⟨U,V⟩
    intro hp
    obtain ⟨X,M,N,y,g,v⟩ := strata hp
    obtain ⟨b,hb⟩ := place_of_keys g.rows
    obtain ⟨c,hc⟩ := place_of_keys g.columns
    refine ⟨y,b,c,reflectKeys y (Xᶜ),(M ∪ N)ᶜ,N,?_,
      ⟨?_,?_,?_,g.signs,?_⟩,v⟩
    · rw [labels,reflect_twice,compl_compl,omitted g.separate,← hb,← hc]
    · rw [reflect_card,key_compl,g.size]
    · intro hz
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
      exact Finset.mem_compl.mp hx ((sub_eq_zero.mp he) ▸ g.shared)
    · rw [key_compl,g.length]
    · exact Finset.disjoint_left.mpr fun x hx hn =>
        Finset.mem_compl.mp hx (Finset.mem_union.mpr (.inr hn))
  · rintro ⟨y,b,c,K,H,N,rfl,h,v⟩
    exact h.realize v y b c

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
