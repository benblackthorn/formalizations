module

public import Cyc22DigitsLabelCentralFlatQuadArrayChannels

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

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

variable {X Y : Array11} {u v : F} {E : Keys}

/-- Numbered mask pair after affine changes of the frame data. -/
abbrev placeFrame (b c : Bool) (x a w d : F) (y t : Quartet) (u v : F) (N : Keys) :=
  numbered b c (shift4 x a y) (shift4 x a t) (changeKey w d u)
    (changeKey w d v) (changeKeys w d N)

theorem swap_frame (b c : Bool) (x a w d : F) (y t : Quartet) (u v : F) (N : Keys) :
    other (placeFrame b c x a w d y t u v N) =
      placeFrame (!b) (!c) x a w d t y v u N := by
  simp only [placeFrame,numbered,other,paired_swap,markedColumn,marked_flip]

theorem marked_frame (hd : d ≠ 0) (hm : Marks u v N) (hn : N.card = 4) (w : F) :
    InBand (changeKey w d u) (changeKey w d v) (changeKeys w d N) := by
  have hc : (changeKeys w d N).card = 4 := (moved_card w hd N).trans hn
  exact ⟨⟨fun e => hm.apart (change_inj w hd e),mt (change_mem w hd).mp hm.un,
    mt (change_mem w hd).mp hm.vn⟩,by omega,by omega⟩

theorem Witness.actual (h : Witness X Y y t u v N E) (q : C22ProjectiveRoot)
    (b c : Bool) (x w : F) (ha : a₀ ≠ 0) (hd : d ≠ 0)
    (hy : Separated y) (ht : Separated t) (hm : Marks u v N) (hn : N.card = 4) :
    let p := placeFrame b c x a₀ w d y t u v N
    p ∈ sectorMasks q 6 ∧ lineBin q p = (0,11-(5+(11-(dark u N ∪ E).card))) := by
  have hl := four_sites (shift_clean x ha ht)
  have hr := four_sites (shift_clean x ha hy)
  have hc := marked_frame hd hm hn w
  have hv := mark5 c hc ((moved_card w hd N).trans hn)
  have hw := h.channels q x w ha hd
  obtain ⟨hs,_,he⟩ := rank_bin (four_data b hl hr).1 hv.1 (band_fit b hl hr hv)
    (place_sides b (positions (shift4 x a₀ t))ᶜ (positions (shift4 x a₀ y)))
    (place_sides c (bright (changeKey w d v) (changeKeys w d N))
      (dark (changeKey w d u) (changeKeys w d N))) hw
  exact ⟨(six_fit b hl hr hv).mpr hs,he.trans (h.sizes q x w ha hd hy ht hm.vn hn)⟩

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
