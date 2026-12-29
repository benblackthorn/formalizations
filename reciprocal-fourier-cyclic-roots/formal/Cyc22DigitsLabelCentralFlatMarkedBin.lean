module

public import Cyc22DigitsLabelCentralFlatMarkedSites
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Residues sharing the function value at a specified site. -/
@[expose] def level (g : F → ℂ) (s : F) : Keys := by
  classical
  exact Finset.univ.filter fun x => g s = g x

theorem level_mem {g : F → ℂ} {s x : F} : x ∈ level g s ↔ g s = g x := by
  classical
  simp only [level,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Exceptional value equal to zero or twice the signal at the marked residue. -/
abbrev missingTone (M : Signal) (v : F) (τ : ℂ) : Prop := τ = 0 ∨ τ = 2 * M v

/-- Request level size less two and indicator of the missing tone. -/
@[expose] def markedBin (q : C22ProjectiveRoot) (N : Keys) (u v y z s : F) : ℕ × ℕ := by
  classical
  let g := request q N u v y z
  exact ((level g s).card - 2,if missingTone (pulseAt q u y z) v (g s) then 1 else 0)

variable (q : C22ProjectiveRoot) {N : Keys} {u v s t y z : F}

theorem major_sites (N : Keys) (u v y z s : F) :
    live (offerMajor q N u v y z s) = (level (request q N u v y z) s)ᶜ := by
  ext x
  rw [live_mem,Finset.mem_compl,level_mem]
  exact not_congr (supplied_zero q v N (pulseAt q u y z) _ x)

open Classical in
theorem tone_count (m : Marks u v N) (hyz : y ≠ z) (τ : ℂ) :
    11 - ((live (plusDemand q u v y z N τ)).card + (live (minusDemand q u v y z N τ)).card) =
      if missingTone (pulseAt q u y z) v τ then 1 else 0 := by
  classical
  have hc : ((dark u N)ᶜ).card = 11-(N.card+1) := by
    rw [Finset.card_compl,ZMod.card,dark,Finset.card_insert_of_notMem m.un]
  have hn := Finset.card_pos.mpr (show ((dark u N)ᶜ).Nonempty from ⟨v,bright_hole m⟩)
  have hm : 2 * pulseAt q u y z v ≠ 0 :=
    mul_ne_zero two_ne_zero (fun h => m.apart.symm ((pulse_zero q u hyz v).mp h))
  rw [exact_plus q m hyz,exact_minus q m hyz]
  by_cases h₀ : τ = 0
  · have h₁ : τ ≠ 2 * pulseAt q u y z v := fun h => hm (h.symm.trans h₀)
    rw [ite_eq_left h₀,ite_eq_right h₁,
      ite_eq_left (show missingTone (pulseAt q u y z) v τ from .inl h₀)]
    omega
  rw [ite_eq_right h₀,Finset.card_insert_of_notMem m.vn]
  by_cases h₁ : τ = 2 * pulseAt q u y z v
  · rw [ite_eq_left h₁,Finset.card_erase_of_mem (bright_hole m),
      ite_eq_left (show missingTone (pulseAt q u y z) v τ from .inr h₁)]
    omega
  · rw [ite_eq_right h₁,ite_eq_right (not_or.mpr ⟨h₀,h₁⟩)]
    omega

theorem marked_read (b c : Bool) (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (he : request q N u v y z s = request q N u v y z t) :
    lineBin q (pairedRow b {s,t} {y,z},markedColumn c u v N) = markedBin q N u v y z s := by
  classical
  rw [(marked_rank_bin b c m hst hyz he).2.2]
  apply Prod.ext
  · change 11 - ((live (offerMajor q N u v y z s)).card + (live (offerMinor q u y z)).card) =
      (level (request q N u v y z) s).card - 2
    rw [major_sites,pulse_live q u hyz,Finset.card_compl,ZMod.card,Finset.card_pair hyz]
    have hbound := key_bound (level (request q N u v y z) s)
    omega
  · exact tone_count q m.toMarks hyz (request q N u v y z s)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
