module

public import Cyc22DigitsLabelCentralFlatQuadNormalizeBare

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

/-- Retain both column anchors, every row site and both parity
choices. The affine shift r remains free for later recentering. -/
theorem bare_frame {p : Masks} (hp : p ∈ bareSix q) :
    ∃ (b c : Bool) (y t : Quartet) (w d : F) (N : Keys),
      p = numbered b c y t (changeKey w d (-1)) (changeKey w d 1) (changeKeys w d N) ∧
      d ≠ 0 ∧ Separated y ∧ Separated t ∧ Outside N ∧
      ∀ r : F, Tested q (shift4 r d y) (shift4 r d t) N := by
  obtain ⟨U,V⟩ := p
  obtain ⟨b,c,y,t,u,v,N,hy,ht,hm,hn,he⟩ := six_labels (Finset.mem_filter.mp hp).1
  rw [← he] at hp ⊢
  obtain ⟨w,d,hd,hu,hv⟩ := anchors hm.apart
  obtain ⟨K,hK⟩ := pull_keys w hd N
  subst u v N
  exact ⟨b,c,y,t,w,d,K,rfl,hd,hy,ht,normalized hd hy ht hm hn hp⟩

theorem enter_jet (h : Tested q y t N) (hn : n ≤ 3) :
    jet (integralVolume (markedGrid (-1) 1 N y t (instrument t) (instrument y))) n = 0 :=
  h.zeros hn

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
