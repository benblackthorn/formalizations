module

public import Cyc22PaleyBandEightTieTableau
import Mathlib.Data.Finset.Card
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

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

variable {q : C22ProjectiveRoot} {K H N L I J : Keys}
  {U V : Shore} {y z : F} {b d : Bool}

theorem even_first {M : Keys} (h : keys V 0 = M ∧ keys V 1 = N) :
    V = place false M N := by
  have hr : (keys V 0 = M ∧ keys V 1 = N) ∨ (keys V 1 = M ∧ keys V 0 = N) := .inl h
  obtain ⟨c,hc⟩ := place_of_keys hr
  cases c
  · exact hc
  · have he := congrArg (fun T => keys T 0) hc
    simp [place,pack_even,h.1] at he
    simpa [place,he] using hc

theorem tie_inj (h : Tableau K H N) (t : Tableau L I J)
    (he : labels y b false K H N = labels z d false L I J) :
    y = z ∧ b = d ∧ K = L ∧ H = I ∧ N = J := by
  have hu := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  unfold labels at hu hv
  dsimp only at hu hv
  obtain ⟨hb,hk,hy⟩ := place_unique
    (by rw [(h.row y).1,Finset.card_singleton]; decide)
    (by rw [(t.row z).1,Finset.card_singleton]; decide) hu
  have hh : (H ∪ N)ᶜ = (I ∪ J)ᶜ := by
    simpa [place,pack_even] using congrArg (fun V => keys V 0) hv
  have hn : N = J := by simpa [place,pack_odd] using congrArg (fun V => keys V 1) hv
  have hy' : y = z := Finset.singleton_inj.mp hy
  subst z
  subst J
  refine ⟨rfl,hb,?_,?_,rfl⟩
  · have hk' := congrArg (fun S : Keys => reflectKeys y (Sᶜ)) hk
    simpa only [compl_compl,reflect_twice] using hk'
  · have hh' := congrArg (fun S : Keys => (S ∪ N)ᶜ) hh
    simpa only [omitted h.apart,omitted t.apart] using hh'

theorem tie_iff {T : Masks} :
    T ∈ tied q ↔ ∃ y b K H N, T = labels y b false K H N ∧
      Tableau K H N ∧ Circuit q K H N := by
  constructor
  · rcases T with ⟨U,V⟩
    intro hp
    obtain ⟨X,M,N,y,g,v⟩ := tie_strata hp
    obtain ⟨b,hb⟩ := place_of_keys g.rows
    have hc := even_first g.columns
    refine ⟨y,b,reflectKeys y (Xᶜ),(M ∪ N)ᶜ,N,?_,⟨?_,?_,?_,g.signs,?_⟩,v⟩
    · rw [labels,reflect_twice,compl_compl,omitted g.separate,← hb,← hc]
    · rw [reflect_card,key_compl,g.size]
    · intro hz
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
      exact Finset.mem_compl.mp hx ((sub_eq_zero.mp he) ▸ g.shared)
    · rw [key_compl,g.length]
    · exact Finset.disjoint_left.mpr fun x hx hn =>
        Finset.mem_compl.mp hx (Finset.mem_union.mpr (.inr hn))
  · rintro ⟨y,b,K,H,N,rfl,h,v⟩
    exact h.realize v y b

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
