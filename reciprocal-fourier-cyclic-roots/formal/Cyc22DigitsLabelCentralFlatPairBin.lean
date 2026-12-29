module

public import Cyc22DigitsLabelCentralFlatChannelsOut
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (sign_neg)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Fibre-size and diagonal data for a pair of endpoints. -/
@[expose] def pairBin (y z s : F) : ℕ × ℕ := by
  classical
  exact ((fibre y z s).card-2,if diagonal y z s then 1 else 0)

variable {y z s t : F}

theorem response_bin (q : C22ProjectiveRoot) (h : F) (d : Bool)
    (s : F) (hyz : y ≠ z) :
    channelBin q (majorWave q h d y z s) (minorWave q h d y z s) = pairBin y z s := by
  classical
  rw [channelBin,major_live,minor_live q h d s hyz,Finset.card_pair hyz,
    Finset.card_compl,ZMod.card]
  have hm := synth_count q (palette_sound h d) (response q h (tone d) y z s)
  unfold majorWave minorWave
  rw [hm,response_live q h d s hyz]
  apply Prod.ext
  · change 11 - (11-(fibre y z s).card+2) = (fibre y z s).card - 2
    have bound := Finset.card_le_univ (fibre y z s)
    rw [ZMod.card] at bound
    omega
  · by_cases hd : diagonal y z s
    · simp only [pairBin,ite_eq_left hd,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,ZMod.card]
    · simp only [pairBin,ite_eq_right hd,Finset.card_univ,ZMod.card]

theorem pair_read (q : C22ProjectiveRoot) (b : Bool) (p : ColumnCode)
    (hst : s ≠ t) (hyz : y ≠ z) (hs : same y z t s) :
    lineBin q (pairedRow b {s,t} {y,z},physicalColumn p) = pairBin y z s := by
  obtain ⟨c,h,d⟩ := p
  exact (ordered_rank_bin q h d b c hst hyz hs).2.2.trans (response_bin q h d s hyz)

theorem not_full_diagonal (hd : diagonal y z s) : pairBin y z s ≠ (0,0) := by
  classical
  intro e
  have h := congrArg Prod.snd e
  change (if diagonal y z s then (1 : ℕ) else 0) = 0 at h
  rw [ite_eq_left hd] at h
  exact Nat.one_ne_zero h

/-- If the original marked rows agree off the diagonal, then
the two reversed tones are diagonal on the other shore. -/
theorem complementary_marks (hs : same y z t s) (hd : ¬diagonal y z s) :
    diagonal s t y ∧ diagonal s t z := by
  obtain ⟨hy,hz⟩ := hs.resolve_right (fun h => hd h.2)
  unfold hit C22Digits.Center.tone at hy hz
  constructor
  · unfold diagonal hit C22Digits.Center.tone
    rw [← neg_sub y s,← neg_sub y t,sign_neg,sign_neg,hy]
  · unfold diagonal hit C22Digits.Center.tone
    rw [← neg_sub z s,← neg_sub z t,sign_neg,sign_neg,hz]

/-- Independent joint test on the literal simultaneous complement.
Even the all-live marginal cannot pass it. -/
theorem pair_no_joint (q : C22ProjectiveRoot) (b : Bool) (p : ColumnCode)
    (hst : s ≠ t) (hyz : y ≠ z) (hs : same y z t s) :
    ¬Joint q (pairedRow b {s,t} {y,z},physicalColumn p) := by
  obtain ⟨c,h,d⟩ := p
  intro hj
  have h₀ := hj.1.2.2
  rw [pair_read q b (c,h,d) hst hyz hs] at h₀
  have hn : ¬diagonal y z s := fun hd => not_full_diagonal hd h₀
  obtain ⟨h₁,h₂⟩ := complementary_marks hs hn
  have he : same s t z y := .inr ⟨h₂,h₁⟩
  have h₃ := hj.2.2.2
  change lineBin q ((pairedRow b {s,t} {y,z})ᶜ,(physicalColumn (c,h,d))ᶜ) = (0,0) at h₃
  rw [paired_swap,physical_flip,pair_read q (!b) (!c,h,d) hyz hst he] at h₃
  exact not_full_diagonal h₁ h₃

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
