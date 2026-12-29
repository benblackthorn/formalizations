module

public import Cyc22PaleyReverseEliminate
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- The two row words must be disjoint. The column words C,D may
overlap in any way: the negative equations are used at every d in D. -/
theorem reverse_physical {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (hx : X.card = 4) (hy : Y.card = 4) (ha : Disjoint X Y) (hc : C.card = 7)
    (v : ChannelsAt q X Y C D A B) :
    ∃ h k r t a b c : F, TripleGap X Y h k r ∧ ReverseAxes a b c ∧
      ReverseEquations q X Y D h k r t a b c := by
  have hs : ((X ∪ Y)ᶜ).card = 3 := by
    rw [key_compl,Finset.card_union_of_disjoint ha,hx,hy]
  obtain ⟨h,k,r,hk,hr,kr,e⟩ := reverse_three hs
  have hh : h ∉ X ∪ Y := Finset.mem_compl.mp (by rw [e]; simp)
  have hk' : k ∉ X ∪ Y := Finset.mem_compl.mp (by rw [e]; simp)
  have hr' : r ∉ X ∪ Y := Finset.mem_compl.mp (by rw [e]; simp)
  obtain ⟨t,a,b,c,hb,α,β,γ,hn,hl⟩ :=
    reverse_origin hc v.plus (reverse_positive ha v) (fun t => reverse_hole v t hh)
  exact ⟨h,k,r,t,a,b,c,⟨hx,hy,ha,hk,hr,kr,e⟩,hb,reverse_signed v ha hn hl hk' hr'⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
