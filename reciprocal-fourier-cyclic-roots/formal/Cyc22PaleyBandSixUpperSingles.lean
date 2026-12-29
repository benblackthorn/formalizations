module

public import Cyc22PaleyBandSixUpperCentres
import Mathlib.Data.Finset.Card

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

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem single {R P N : Keys} {s : F} {A B : Signal}
    (g : ChannelsAt q R {s} P N A B) (hr : R.card = 5)
    (hp : 3 ≤ P.card) (hn : 2 ≤ N.card) (hd : Disjoint P N)
    (k : F) {d : F} (he : d ≠ 0) :
    H5 (peel s d R) (tone k d P) (tone k d N) := by
  intro u v
  have w := move s k he g
  rw [show peel s d {s} = ({0} : Keys) by simp [peel]] at w
  exact five_lift u v ((peel_size s he R).trans hr) (by decide)
    (by rw [tone_size k he P]; exact hp) (by rw [tone_size k he N]; exact hn)
    (tone_separate k he hd) w

/-- For a 4+2 column split, always move the minority to ±1.
Both retained orientation bits belong to the original labelled pair. -/
theorem chamber_five_four (h : (U,V) ∈ live q) (m : majority U = 5)
    (n : majority V = 4) :
    ∃ (s k : F) (i : Fin 5) (b c : Bool) (M P : Keys),
      U = facing (arcs s (fourRay i)⁻¹ M) {s} b ∧
      V = facing (arcs k (fourRay i) P) (shorter k (fourRay i)) c ∧
      M.card = 5 ∧ P.card = 4 ∧ Disjoint P ({1,-1} : Keys) ∧
      H5 M P {1,-1} ∧ ∃ A B, ChannelsAt q M {0} P {1,-1} A B := by
  obtain ⟨R,L,T,N,b,c,A,B,hu,hv,hr,hl,ht,hp,hn,hs,hd,_,g⟩ := orient_five h m
  obtain ⟨s,rfl⟩ := Finset.card_eq_one.mp hl
  obtain ⟨k,i,rfl⟩ := pair_index (show N.card = 2 by omega)
  have e := inv_ne_zero (four_ray_ne i)
  have h₁ := single g hr hp hn hd k e
  have h₂ := tone_separate k e hd
  have h₃ := move s k e g
  rw [tone_short k (four_ray_ne i)] at h₁ h₂ h₃
  rw [show peel s (fourRay i)⁻¹ {s} = ({0} : Keys) by simp [peel]] at h₃
  refine ⟨s,k,i,b,c,peel s (fourRay i)⁻¹ R,tone k (fourRay i)⁻¹ T,?_,?_,
    (peel_size s e R).trans hr,(tone_size k e T).trans (ht.trans n),h₂,h₁,_,_,h₃⟩
  · rw [undo s e,hu]
  · have he := untone k e T
    rw [inv_inv] at he
    rw [he,hv]

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
