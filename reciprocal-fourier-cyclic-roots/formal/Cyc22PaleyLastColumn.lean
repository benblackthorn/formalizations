module

public import Cyc22PaleyThreeValues
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {C D X Y : Keys} {A B : Signal} {y h : F}

theorem OneHole.exchange (b : OneHole C D h) : OneHole D C h :=
  ⟨b.odd,b.even,b.separate.symm,(Finset.union_comm D C).trans b.all_but⟩

/-- Exchange the two column equations, not the two physical shores. -/
theorem ChannelsAt.exchange (v : ChannelsAt q X Y C D A B) :
    ChannelsAt q X Y D C A (-B) := by
  refine ⟨v.left,?_,?_,?_,fun e => v.nontrivial ⟨e.1,neg_eq_zero.mp e.2⟩⟩
  · intro i hi
    apply v.right i
    intro he
    exact hi (by rw [Pi.neg_apply,he,neg_zero])
  · rw [← sub_eq_add_neg]
    exact v.minus
  · rw [sub_neg_eq_add]
    exact v.plus

theorem restore_negative (b : TwoKeys C D) (hx : X.card = 6)
    (v : ChannelsAt q X {y} C D A B) :
    ∃ l z, OneHole C (insert l D) z ∧ ChannelsAt q X {y} C (insert l D) A B := by
  obtain ⟨z,l,c,hs,hc⟩ := lifted_completion b hx v
  have he := forced_column hs hc hx v
  refine ⟨l,z,?_,⟨v.left,v.right,v.plus,?_,v.nontrivial⟩⟩
  · rw [hc.2.2.2,hc.2.2.1]
    exact colour_hole z c
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl|h
    · rw [ft_sub,Pi.sub_apply,he,sub_self]
    · exact v.minus r h

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
