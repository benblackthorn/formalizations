module

public import Cyc22DigitsLabelCentralFlatQuadTotals
public import Cyc22DigitsLabelCentralFlatJetPunch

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

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

/-- Eleven-site mask with minority five and a single doubled key. -/
abbrev Marked5 (V : Shore) :=
  V.card = 11 ∧ bandMinority V = 5 ∧ doubles V = 1

theorem six_gate :
    (U,V) ∈ sectorMasks q 6 ↔
      U.card = 11 ∧ bandMinority U = 4 ∧ Marked5 V ∧
      (c22OrderedFourierMinor q U V).rank = 10 := by
  rw [sector_mem]
  constructor
  · rintro ⟨⟨hu,hv,hb,ho,hd,_,hr⟩,hs⟩
    have h₂ : bandMinority U ≠ 2 := by
      intro h
      simp only [sector,ite_eq_left h] at hs
      split at hs
      · exact (by decide : (0 : Fin 8) ≠ 6) hs
      exact (by decide : (1 : Fin 8) ≠ 6) hs
    have h₃ : bandMinority U ≠ 3 := by
      intro h
      simp only [sector,ite_eq_right h₂,ite_eq_left h] at hs
      split at hs
      · exact (by decide : (2 : Fin 8) ≠ 6) hs
      split at hs
      · exact (by decide : (3 : Fin 8) ≠ 6) hs
      exact (by decide : (4 : Fin 8) ≠ 6) hs
    refine ⟨hu,by omega,⟨hv,by omega,?_⟩,hr⟩
    by_contra hn
    simp only [sector,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right hn] at hs
    split at hs
    · exact (by decide : (5 : Fin 8) ≠ 6) hs
    exact (by decide : (7 : Fin 8) ≠ 6) hs
  rintro ⟨hu,hb,⟨hv,he,hv₀⟩,hr⟩
  refine ⟨⟨hu,hv,by omega,by omega,by omega,by omega,hr⟩,?_⟩
  simp only [sector,hb,he,hv₀]; decide

theorem band_fit (b : Bool) (ht : T.card = 4) (hy : Y.card = 4) (hv : Marked5 V) :
    Fits (pairedRow b T Y,V) := by
  obtain ⟨hu,hb⟩ := four_data b ht hy
  obtain ⟨hv,he,hr⟩ := hv
  obtain ⟨ha,_,hu'⟩ := split_numbers (pairedRow b T Y)
  have hc := (split_numbers V).1
  change majority (pairedRow b T Y) + doubles V ≤ V.card ∧
    doubles (pairedRow b T Y) + majority V ≤ V.card
  omega

theorem mark5 (c : Bool) (m : InBand u v N) (hn : N.card = 4) :
    Marked5 (markedColumn c u v N) := by
  obtain ⟨ha,hb,hc⟩ := marked_data c m
  exact ⟨ha,by omega,hc⟩

theorem pin_data (c : Bool) (hn : h ≠ k) : Marked5 (pinC c h k) ∧ Marked5 (pinR c h k) :=
  ⟨mark5 c (cut_band hn) (cut_card hn),mark5 c (reverse_band (cut_band hn)) (cut_card hn)⟩

theorem six_fit (b : Bool) (ht : T.card = 4) (hy : Y.card = 4) (hv : Marked5 V) :
    (pairedRow b T Y,V) ∈ sectorMasks q 6 ↔
      (c22OrderedFourierMinor q (pairedRow b T Y) V).rank = 10 :=
  six_gate.trans ⟨fun e => e.2.2.2,fun e =>
    ⟨(four_data b ht hy).1,(four_data b ht hy).2,hv,e⟩⟩

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
