module

public import Cyc22DigitsLabelCentralFlatQuadDeck0
public import Cyc22DigitsLabelCentralFlatQuadDeck1
public import Cyc22DigitsLabelCentralFlatQuadDeck2
public import Cyc22DigitsLabelCentralFlatQuadDeck3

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

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

theorem tickets (i : Fin 4) : ∀ k, cardTest i k := by
  fin_cases i
  · exact tickets0
  · exact tickets1
  · exact tickets2
  exact tickets3

/-- Quartet stored on a selected card. -/
abbrev pocket (i : Fin 4) (k : Fin (nCard i)) := (cardAt i k).t
/-- Forward pair of counts with second coordinate fixed at one. -/
abbrev directed (i : Fin 4) (k : Fin (nCard i)) : ℕ × ℕ := ((cardAt i k).first,1)
/-- Opposite and overlap counts on the selected card. -/
abbrev reversed (i : Fin 4) (k : Fin (nCard i)) :=
  ((cardAt i k).opposite,(cardAt i k).overlap)

/-- Grid masks from affine images of the representative and the selected quartet. -/
abbrev impression (b c : Bool) (h : F) (d : Bool) (r a : F)
    (i : Fin 4) (k : Fin (nCard i)) :=
  grid b c h d (shift4 r a (cloud i)) (shift4 r a (pocket i k))

theorem card_paid (q : C22ProjectiveRoot) (b c : Bool) (h : F) (d : Bool) (r : F)
    (ha : a ≠ 0) (i : Fin 4) (k : Fin (nCard i)) :
    let p := impression b c h d r a i k
    p ∈ sectorMasks q 5 ∧ lineBin q p = directed i k ∧
    lineBin q (other p) = reversed i k ∧
    ((reversed i k).2 = 1 →
      CentreZero q d (shift4 r a (pocket i k)) (shift4 r a (cloud i))) := by
  obtain ⟨ht,hz,hw⟩ := tickets i k
  obtain ⟨hm,h₁,_⟩ := ticket_paid q b c h d r ha (cloud_clean i) ht hz
  obtain ⟨_,h₂,h₃⟩ := ticket_paid q (!b) (!c) h d r ha ht (cloud_clean i) hw
  refine ⟨hm,h₁,?_,h₃⟩
  change lineBin q (other (grid b c h d (shift4 r a (cloud i))
    (shift4 r a (pocket i k)))) = _
  rw [paired_grid]
  exact h₂

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
