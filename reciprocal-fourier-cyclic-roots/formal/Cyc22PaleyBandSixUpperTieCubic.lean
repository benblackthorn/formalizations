module

import Cyc22PaleyBandSixUpperOppositePair
public import Cyc22PaleyBandSixUpperTieSigns

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Tied

variable {P N : Keys} {s A B C D m a b c d : F} {f g : Tape}

/-- Normalization and low coefficient identities in the balanced sign case. -/
structure BalancedSigns (P N : Keys) (A : F) (f : Tape) : Prop where
  unit : A ≠ 0
  live : f 0 3 ≠ 0
  low : f 0 1 = A*f 0 3
  high : f 0 4 = 0
  six : ∃ q y z w, Six (P ∪ N) 0 (2*A) q y z w
  opposite : ∃ l : F, l ≠ 0 ∧ P = X (-3*l) l ∧ N = Y (-3*l) l

theorem balanced_signs (sign : SignedPair P N s A B C D)
    (t : FiveLaw P N m a b c d f g) (hl : f 0 4 = 0) :
    a = 0 ∧ BalancedSigns P N A f := by
  obtain ⟨hi,rfl,rfl,h₁,hB⟩ := cubic_side sign t hl
  have p := centre_three sign.plus
  have n : Three N C D := centre_three (by simpa only [neg_zero] using sign.minus)
  have hd : P ≠ N := by
    intro e
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < P.card by rw [p.size]; decide)
    have hx' := p.root x hx
    have hx'' := n.root x (by rwa [← e])
    exact hB ((sub_eq_zero.mp hx').symm.trans (sub_eq_zero.mp hx''))
  have ht := combined sign
  rw [show C+C-0^2 = 2*C by ring] at ht
  exact ⟨cubic_zero ht t hi,three_ne p,hi,h₁,hl,⟨_,_,_,_,ht⟩,Reduce.opposite_pair p n hd⟩

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
