module

public import Cyc22DigitsLabelCentralFlatQuadSevenFrame
public import Cyc22DigitsLabelCentralFlatQuadCodes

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

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

theorem seven_gate :
    (U,V) ∈ sectorMasks q 7 ↔
      U.card = 11 ∧ bandMinority U = 4 ∧ V.card = 11 ∧ bandMinority V = 5 ∧
      2 ≤ doubles V ∧ doubles V ≤ 3 ∧ (c22OrderedFourierMinor q U V).rank = 10 := by
  rw [sector_mem]
  constructor
  · rintro ⟨⟨hu,hv,hb,ho,hd,hr,hk⟩,hs⟩
    have h₂ : bandMinority U ≠ 2 := by
      intro h
      simp only [sector,ite_eq_left h] at hs
      split at hs
      · exact (by decide : (0 : Fin 8) ≠ 7) hs
      exact (by decide : (1 : Fin 8) ≠ 7) hs
    have h₃ : bandMinority U ≠ 3 := by
      intro h
      simp only [sector,ite_eq_right h₂,ite_eq_left h] at hs
      split at hs
      · exact (by decide : (2 : Fin 8) ≠ 7) hs
      split at hs
      · exact (by decide : (3 : Fin 8) ≠ 7) hs
      exact (by decide : (4 : Fin 8) ≠ 7) hs
    simp only [sector,ite_eq_right h₂,ite_eq_right h₃] at hs
    split at hs
    · exact ((by decide : (5 : Fin 8) ≠ 7) hs).elim
    split at hs
    · exact ((by decide : (6 : Fin 8) ≠ 7) hs).elim
    exact ⟨hu,by omega,hv,by omega,by omega,by omega,hk⟩
  rintro ⟨hu,hb,hv,he,hl,hh,hk⟩
  have h₀ : doubles V ≠ 0 := by omega
  have h₁ : doubles V ≠ 1 := by omega
  refine ⟨⟨hu,hv,by omega,by omega,by omega,by omega,hk⟩,?_⟩
  simp only [sector,hb,ite_eq_right (by decide : (4 : ℕ) ≠ 2),
    ite_eq_right (by decide : (4 : ℕ) ≠ 3),
    ite_eq_right h₀,ite_eq_right h₁]

theorem project_inter (D J : Keys) : Dᶜ ∩ J = J \ D := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_compl,Finset.mem_sdiff,and_comm]

theorem Frame.strict (h : Frame Y T D J) : J.card < (Dᶜ).card := by
  rw [Finset.card_compl,ZMod.card,h.d,h.j]; decide

theorem Frame.columns (h : Frame Y T D J) (c : Bool) :
    (place c Dᶜ J).card = 11 ∧ bandMinority (place c Dᶜ J) = 5 ∧
      doubles (place c Dᶜ J) = (J \ D).card := by
  obtain ⟨hv,he,hr⟩ := place_data c h.strict.le
  rw [Finset.card_compl,ZMod.card,h.d,h.j] at hv
  rw [h.j] at he
  rw [project_inter] at hr
  exact ⟨hv,he,hr⟩

theorem Frame.fits (h : Frame Y T D J) (b c : Bool) : Fits (face b c Y T D J) := by
  obtain ⟨hu,hb⟩ := four_data b h.t h.y
  obtain ⟨hv,he,hr⟩ := h.columns c
  obtain ⟨ha,_,hd⟩ := split_numbers (pairedRow b T Y)
  have hc := (split_numbers (place c Dᶜ J)).1
  have hh := h.hi
  change majority (pairedRow b T Y) + doubles (place c Dᶜ J) ≤ (place c Dᶜ J).card ∧
    doubles (pairedRow b T Y) + majority (place c Dᶜ J) ≤ (place c Dᶜ J).card
  omega

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
