module

public import Cyc22PaleyEightNoSpareTwoForced
public import Cyc22SevenZeroSplit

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

namespace TwoCut

open FiveCut FourCut

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal} {h : F}

theorem Fixed.impossible (f : Fixed q X Y C D A B h) : False := by
  obtain ⟨x,hx,ix⟩ := quartet f.x
  obtain ⟨y,hy,iy⟩ := quartet f.y
  obtain ⟨t,k⟩ := f.toActive.inner
  obtain ⟨a,b,c,d,i,j,l,n,g⟩ := f.probes hx hy ix iy k
  exact g.contradiction (f.aligned ix iy g) i j l n

/-- The 6+3 column split with exactly two shared keys is impossible
on disjoint 4+4 rows for every original positive mask pair. -/
theorem no_six_two (q : C22ProjectiveRoot) : SevenOne.NoSixTwo q := by
  intro U V p r u s v
  obtain ⟨C,D,A,B,f⟩ := actual p r u s v
  obtain ⟨_,_,g⟩ := f.normalize
  exact g.impossible

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
