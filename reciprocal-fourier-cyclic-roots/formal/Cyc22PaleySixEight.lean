module

public import Cyc22PaleyPascalPhysical
public import Cyc22PaleyQuarticPair
public import Cyc22SquareLossBudget
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem six_eight_column_gap {V : Shore} (hv : V.card = 8)
    (hm : majority V = 4) (hd : doubles V = 0) :
    ∃ h k r, TripleGap (keys V 0) (keys V 1) h k r := by
  have ht := key_total V
  have hk := key_majority V
  have ha : Disjoint (keys V 0) (keys V 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ((key_inter V).trans hd))
  have h₀ : (keys V 0).card = 4 := by omega
  have h₁ : (keys V 1).card = 4 := by omega
  have hs : ((keys V 0 ∪ keys V 1)ᶜ).card = 3 := by
    rw [key_compl,Finset.card_union_of_disjoint ha,h₀,h₁]
  obtain ⟨h,k,r,hh,hr,hkr,e⟩ := Finset.card_eq_three.mp hs
  exact ⟨h,k,r,⟨h₀,h₁,ha,hh,hr,hkr,e⟩⟩

/-- No restriction on the common residues of the two row words. -/
theorem six_eight_rank (q : C22ProjectiveRoot) {U V : Shore}
    (hu : U.card = 6) (hv : V.card = 8) (hf : Fits (U,V)) :
    (c22OrderedFourierMinor q U V).rank = 6 := by
  have hz := loss_nonneg q (sites (U,V))
  simp only [loss_sites] at hz
  change 0 ≤ (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hz
  by_contra hn
  have hl : 0 < loss q (sites (U,V)) := by
    rw [loss_sites]
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ)
    omega
  obtain ⟨hs,he,ht⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  obtain ⟨ha,hb,_⟩ := split_numbers U
  obtain ⟨hd,hk,_⟩ := split_numbers V
  have hm : majority U = 5 := by omega
  have h₁ : majority V = 4 := by omega
  have h₂ : doubles V = 0 := by omega
  obtain ⟨h,k,r,g⟩ := six_eight_column_gap hv h₁ h₂
  apply hn
  rw [← hu]
  apply guard_physical
  intro a b hs' hm' A B hp hq
  exact quartic_either g (hs'.trans hu) (hm'.trans hm) hp hq

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
