module

public import Cyc22PaleyUnequal
public import Cyc22PaleyNineMask
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- No row subset gives a positive seven-by-ten site with these columns. -/
abbrev NoEightParent (q : C22ProjectiveRoot) (U V : Shore) : Prop :=
  ∀ W ⊆ U, (W,V) ∉ positiveSites q 7 10

private theorem pack_inside {E L : Keys} {U : Shore} (he : E ⊆ keys U 0) (hl : L ⊆ keys U 1) :
    pack E L ⊆ U := by
  have h : pack E L ⊆ pack (keys U 0) (keys U 1) :=
    pack_sub (by rw [pack_even]; exact he) (by rw [pack_odd]; exact hl)
  rwa [pack_keys] at h

variable {q : C22ProjectiveRoot} {U V : Shore} {y h : F} {A B : Signal}

theorem no_spike_even (hn : NoEightParent q U V) (hh : OneHole (keys V 0) (keys V 1) h)
    (hx : (keys U 0).card ≤ 9) (hy : y ∈ keys U 1)
    (v : ChannelsAt q (keys U 0) {y} (keys V 0) (keys V 1) A B) : False := by
  obtain ⟨b,c,hs,he,ho⟩ := (channels_iff_colour q hh y hx).mp ⟨A,B,v⟩
  have hv : colCode (h,c) = V := by
    change pack (unshift h (colour c)) (unshift h (colour (!c))) = V
    rw [← he,← ho,pack_keys]
  apply hn (rowCode (y,b,false)) (pack_inside hs (Finset.singleton_subset_iff.mpr hy))
  rw [← hv]
  exact codes_positive q _ _

theorem no_spike_odd (hn : NoEightParent q U V) (hh : OneHole (keys V 0) (keys V 1) h)
    (hx : (keys U 1).card ≤ 9) (hy : y ∈ keys U 0)
    (v : ChannelsAt q (keys U 1) {y} (keys V 0) (keys V 1) A B) : False := by
  obtain ⟨b,c,hs,he,ho⟩ := (channels_iff_colour q hh y hx).mp ⟨A,B,v⟩
  have hv : colCode (h,c) = V := by
    change pack (unshift h (colour c)) (unshift h (colour (!c))) = V
    rw [← he,← ho,pack_keys]
  apply hn (rowCode (y,b,true)) (pack_inside (Finset.singleton_subset_iff.mpr hy) hs)
  rw [← hv]
  exact codes_positive q _ _

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
