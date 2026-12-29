module

public import Cyc22PaleyEightNoSpareThreeRoots

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace ThreeCut

open FiveCut FourCut

variable {X Y C D : Keys} {x y : Quartet} {m : CentralFold.TripleJets.Labels}

/-- The two branches are never identified. A negative scale will
implement the second branch on the same physical row labels. -/
abbrev Order (X Y : Keys) :=
  (X = R ∧ Y = backwards) ∨ (X = backwards ∧ Y = R)

theorem Ready.orientation (k : Ready X Y C D) (f : Observed X Y C D x y m) :
    Order X Y ∧ (datum (slots x)).u ≠ (datum (slots y)).u ∧
      (datum (slots x)).q ≠ 0 := by
  obtain ⟨t,ht,et⟩ := pack_three k.toPanels.omitted
  obtain ⟨n,p⟩ := k.pinned f ht et
  have a := degrees (k.product f ht et)
  obtain ⟨b,r,d,s,c⟩ := forced a n p
  obtain ⟨l,h⟩ := f.factors k.x0
  rw [b,d] at l
  rw [b,r,s] at h
  refine ⟨?_,?_,?_⟩
  · rcases c with u | u
    · rw [u] at l h
      exact Or.inl ⟨same_roots l row_shape,same_roots h back_shape⟩
    rw [u] at l h
    rw [neg_neg] at h
    exact Or.inr ⟨same_roots l back_shape,same_roots h row_shape⟩
  · intro he
    have z : cAt x = cAt y := by rw [cAt,cAt,beta,beta,he]
    have e := z.trans r
    rcases c with t | t
    · rw [t] at e
      exact (by decide : (3:F) ≠ -3) e
    rw [t] at e
    exact (by decide : (-3:F) ≠ - -3) e
  intro z
  rw [bAt,alpha,z,zero_div,neg_zero] at b
  exact (by decide : (0:F) ≠ 6) b

theorem Ready.vanish (k : Ready X Y C D) (f : Observed X Y C D x y m)
    {v : F} (h : v ∈ C \ D) : (datum (border m v)).u = 0 := by
  obtain ⟨_,a,b⟩ := k.orientation f
  exact f.all_zero k.x0 a b h

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
