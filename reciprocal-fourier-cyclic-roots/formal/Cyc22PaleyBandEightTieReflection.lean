module

import Cyc22BandEightConstantRowsShore
public import Cyc22PaleyBandEightTieEvenCut
import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming different → apart_neg

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

variable {K : Keys} {t : F}

theorem EvenKeys.sum (h : EvenKeys K) : (∑ x ∈ K, x) = 0 := by
  have he : (∑ x ∈ K, -x) = ∑ x ∈ K, x := by
    refine Finset.sum_bij (fun x _ => -x) h (fun _ _ _ _ hd => neg_injective hd)
      ?_ (fun _ _ => rfl)
    exact fun x hx => ⟨-x,h x hx,neg_neg _⟩
  rw [Finset.sum_neg_distrib] at he
  apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
  linear_combination -he

theorem EvenKeys.wave (h : EvenKeys K) (q : C22ProjectiveRoot) (t : F) :
    (∑ x ∈ K, capWave q (x*(-t))) = ∑ x ∈ K, capWave q (x*t) := by
  refine Finset.sum_bij (fun x _ => -x) h (fun _ _ _ _ hd => neg_injective hd) ?_ ?_
  · exact fun x hx => ⟨-x,h x hx,neg_neg _⟩
  · exact fun x _ => by rw [show x*(-t)= -x*t by ring]

theorem inside_pair (h : EvenKeys K) (hc : K.card = 4)
    (hz : 0 ∉ K) (ht : t ∈ K) :
    ∃ a ∈ K.erase t, -a ∈ K.erase t ∧ a ≠ -a := by
  have he : ∃ a ∈ K, a ∉ ({t,-t} : Keys) := by
    by_contra h₀
    have hs : K ⊆ ({t,-t} : Keys) := by
      intro a ha
      by_contra hn
      exact h₀ ⟨a,ha,hn⟩
    have hd := Finset.card_le_card hs
    have hn : t ≠ 0 := fun e => hz (e ▸ ht)
    rw [hc,Finset.card_insert_of_notMem (by simp [apart_neg hn] : t ∉ ({-t} : Keys)),
      Finset.card_singleton] at hd
    omega
  obtain ⟨a,ha,hn⟩ := he
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  have hu : -a ≠ t := fun e => hn.2 (by linear_combination -e)
  exact ⟨a,Finset.mem_erase.mpr ⟨hn.1,ha⟩,Finset.mem_erase.mpr ⟨hu,h a ha⟩,
    apart_neg (fun e => hz (e ▸ ha))⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
