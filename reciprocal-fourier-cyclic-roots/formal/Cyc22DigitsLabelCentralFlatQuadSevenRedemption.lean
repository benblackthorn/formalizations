module

public import Cyc22DigitsLabelCentralFlatQuadSevenPaid

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

variable {g : Sheet} {G : Finset Sheet} {L M : Triple} {δ : F}

theorem redeem (jet : Low.Jets q) (law : Law q) (pay : Purchases G S)
    (f : Frame Y T D J) (h : Singular q Y T D J) (hg : g ∈ G) (hs : g.supports D J) :
    printed S Y T D J := by
  obtain ⟨w,d,hd,rfl,rfl⟩ := hs
  obtain ⟨x,a,ha,h0,hm⟩ := row_slope f.y f.t
  have hy := inv_ne_zero ha
  have hw := inv_ne_zero hd
  have f' := f.travel (-(a⁻¹*x)) (-(d⁻¹*w)) hy hw
  have h' := ride f h (-(a⁻¹*x)) (-(d⁻¹*w)) hy hw
  change Frame (unplace x a Y) (unplace x a T)
    (unplace w d (changeKeys w d g.d)) (unplace w d (changeKeys w d g.j)) at f'
  change Singular q (unplace x a Y) (unplace x a T)
    (unplace w d (changeKeys w d g.d)) (unplace w d (changeKeys w d g.j)) at h'
  rw [take_out w hd,take_out w hd] at f' h'
  obtain ⟨hm',hf⟩ := pay g hg _ _ _ (authorize (g := g) jet law f' h' h0 hm)
  have hoy := funded g f'.y f'.t h0 hm hf x w hd
  rw [put_back x ha,put_back x ha] at hoy
  exact ⟨_,hm',.inl hoy⟩

theorem covering (jet : Low.Jets q) (law : Law q)
    (hc : Columns G q) (pay : Purchases G S) : Covers S q := by
  intro Y T D J f h
  obtain ⟨g,hg,hs⟩ := hc f h
  rcases hs with hs | hs
  · exact redeem jet law pay f h hg hs
  exact reversed (redeem jet law pay f.swap (f.paired h) hg hs)

/-- Column coverage, scalar coefficient tests and a cardinal
bound on normalized seats suffice. No assignment to earlier
positive hands or physical representative search is needed. -/
theorem upper_of_charges (jet : Low.Jets q) (law : Law q)
    (hc : Columns G q) (pay : Purchases G S) (hs : S.card ≤ 49) :
    Upper q :=
  narrow_upper (covering jet law hc pay) hs

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
