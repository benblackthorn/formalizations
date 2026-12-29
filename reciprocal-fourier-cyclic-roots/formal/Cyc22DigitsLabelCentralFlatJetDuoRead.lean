module

public import Cyc22DigitsLabelCentralFlatJetDuoGate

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

theorem Duo.data (m : Duo u v h k N) (c : Bool) :
    (duoColumn c u v h k N).card = 11 ∧
    bandMinority (duoColumn c u v h k N) = N.card+2 ∧
    C22Incidence.doubles (duoColumn c u v h k N) = 2 := by
  have hl := m.high
  have hc := m.sizes.1
  have hd := m.sizes.2
  obtain ⟨ha,hb,hr⟩ := place_data c
    (show (lowSide u v N).card ≤ (highSide h k N).card by omega)
  rw [m.doubles,Finset.card_pair m.uv] at hr
  rw [duoColumn]
  exact ⟨by omega,by omega,hr⟩

theorem duo_fits (b c : Bool) (hy : Clean y) (ht : Clean t) (m : Duo u v h k N) :
    Fits (pairedRow b (Sites t) (Sites y),duoColumn c u v h k N) := by
  obtain ⟨hu,hb⟩ := three_data b (three_keys ht) (three_keys hy)
  obtain ⟨hv,he,hr⟩ := m.data c
  have hl := m.low
  obtain ⟨ha,_,hj⟩ := split_numbers (pairedRow b (Sites t) (Sites y))
  have hs := (split_numbers (duoColumn c u v h k N)).1
  unfold Fits
  dsimp only
  omega

theorem duo_line (b c : Bool) (hy : Clean y) (ht : Clean t)
    (m : Duo u v h k N) (w : DuoAt q y t u v h k N A B) :
    let U := pairedRow b (Sites t) (Sites y)
    let V := duoColumn c u v h k N
    (c22OrderedFourierMinor q U V).rank = 10 ∧
      lineBin q (U,V) = (8-(live A).card,0) := by
  obtain ⟨hr,_,hb⟩ := rank_bin (three_data b (three_keys ht) (three_keys hy)).1
    (m.data c).1 (duo_fits b c hy ht m) (place_sides b _ _) (place_sides c _ _) w
  exact ⟨hr,hb.trans (duo_readback hy ht m w)⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
