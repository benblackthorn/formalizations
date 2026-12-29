module

import Cyc22PaleyBandSixUpperTriple
public import Cyc22PaleyBandSixUpperTieFormal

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

variable {M P N : Keys} {s A B C D m a b c d : F} {f g : Tape}

theorem no_quartic (sign : SignedPair P N s A B C D) (hm : M.card = 5)
    (x : Quintic M m a b c d) (t : FiveLaw P N m a b c d f g) : f 0 4 = 0 := by
  by_contra hl
  obtain ⟨u,e,v,h⟩ := profile sign t hl
  have hu := nonzero h
  obtain ⟨p,n⟩ := centred h.sides
  have hh := kappa_of hu (forced h hm x t)
  rw [hh] at p n
  obtain ⟨i,rfl⟩ := step_onto _ hu
  have hplus := And.intro (three_ne p) (Reduce.product_relation p)
  have hminus := And.intro (three_ne n) (Reduce.product_relation n)
  have h₀ := fixed i e hplus hminus
  apply h.separate
  calc
    _ = v-3*step i+step i*((step i)^2+e+3) := by ring
    _ = 0 := by rw [hh]; exact h₀

/-- On the original masks the entire low sign polynomial is cubic
or lower. No use here of the cubic converse or any weighted total. -/
theorem quartic_absent {q : C22ProjectiveRoot} {U V : Shore} (p : (U,V) ∈ live q)
    (hu : majority U = 5) (hv : majority V = 3) :
    ∃ (z k l : F) (t : Bool) (M P N : Keys) (s A B C D m a b c d : F) (f g : Tape),
      l ≠ 0 ∧ U = facing (arcs z l M) {z} t ∧ V = pack (arcs k l⁻¹ P) (arcs k l⁻¹ N) ∧
      M.card = 5 ∧ SignedPair P N s A B C D ∧ Quintic M m a b c d ∧
      FiveLaw P N m a b c d f g ∧ f 0 4 = 0 := by
  obtain ⟨z,k,l,t,M,P,N,s,A,B,C,D,hl,hU,hV,hm,sg,m,a,b,c,d,f,g,x,w⟩ := actual p hu hv
  exact ⟨z,k,l,t,M,P,N,s,A,B,C,D,m,a,b,c,d,f,g,hl,hU,hV,hm,sg,x,w,no_quartic sg hm x w⟩

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
