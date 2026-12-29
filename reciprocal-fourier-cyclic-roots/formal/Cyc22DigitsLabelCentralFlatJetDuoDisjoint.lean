module

public import Cyc22DigitsLabelCentralFlatJetDuoSingleton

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

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

private theorem same_tail {a b r s : F} (hs : a+b = r+s)
    (hm : a = r ∨ a = s ∨ b = r ∨ b = s) :
    ({a,b} : Keys) = {r,s} := by
  rcases hm with h|h|h|h
  · subst r
    rw [add_left_cancel hs]
  · subst s
    rw [add_comm r a] at hs
    rw [add_left_cancel hs,Finset.pair_comm]
  · subst r
    rw [add_comm a b] at hs
    rw [add_left_cancel hs,Finset.pair_comm]
  · subst s
    rw [add_right_cancel hs]

theorem matched_front (hy : Clean y) (h₀ : y 0 = t 0) (hm : mean t = mean y)
    (hc : y 1 ∈ Sites t ∨ y 2 ∈ Sites t) : Sites y = Sites t := by
  have hs : total y = total t := by rw [← mean_read,← mean_read,hm]
  rw [total,total,h₀,add_assoc,add_assoc] at hs
  have hr : ({y 1,y 2} : Keys) = {t 1,t 2} := by
    apply same_tail (add_left_cancel hs)
    simp only [Sites,Finset.mem_insert,Finset.mem_singleton,← h₀,Ne.symm hy.1,
      Ne.symm hy.2.1,false_or] at hc
    exact or_assoc.mp hc
  rw [Sites,Sites,h₀,hr]

/-- The two actual triples must be disjoint whenever their
means agree, without normalizing any marks or omitting signs. -/
theorem duo_disjoint (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (hm : mean t = mean y) (w : DuoAt q y t u v h k N A B) :
    Disjoint (Sites y) (Sites t) := by
  apply Finset.disjoint_left.mpr
  intro x hx hz
  obtain ⟨y',hy',ey,fy⟩ := first_key hy hx
  obtain ⟨t',ht',et,ft'⟩ := first_key ht hz
  have h₀ := fy.trans ft'.symm
  have hf := (frame_stats ht' ht et).1.trans (hm.trans (frame_stats hy' hy ey).1.symm)
  have hw : DuoAt q y' t' u v h k N A B := by rw [DuoAt,ey,et]; exact w
  exact duo_unequal hy' m hw (matched_front hy' h₀ hf (front_labels hy' ht' m hw h₀))

theorem duo_two_apart (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (hc : N.card = 2) (w : DuoAt q y t u v h k N A B) :
    Disjoint (Sites y) (Sites t) :=
  duo_disjoint hy ht m (duo_mean hy ht m hc w) w

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
