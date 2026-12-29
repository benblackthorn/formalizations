module

public import Cyc22DigitsLabelCentralFlatJetPunch
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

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

/-- For both libraries the ordered pair is (centre, other).
Which is double and which is absent is encoded in C versus R. -/
abbrev pinCodes := (Finset.univ : Finset Bool) ×ˢ doubleHole
/-- Pinned column masks obtained from the column pin codes. -/
abbrev pinsC := pinCodes.image fun a => pinC a.1 a.2.1 a.2.2
/-- Reversed pinned masks obtained from the same codes. -/
abbrev pinsR := pinCodes.image fun a => pinR a.1 a.2.1 a.2.2

theorem pin_mem {c : Bool} {h t : F} : (c,h,t) ∈ pinCodes ↔ h ≠ t := by
  simp only [pinCodes,Finset.mem_product,Finset.mem_univ,true_and,double_mem]

theorem pin_size : pinCodes.card = 220 := by
  rw [pinCodes,Finset.card_product,Finset.card_univ,double_card]; decide

theorem pinsC_size : pinsC.card = 220 := by
  have hi : Set.InjOn (fun a : Bool × F × F => pinC a.1 a.2.1 a.2.2) ↑pinCodes := by
    rintro ⟨c,h,t⟩ hm ⟨c',h',t'⟩ hm' he
    obtain ⟨hc,hh,ht,_⟩ := marked_inj
      (cut_band (pin_mem.mp hm)) (cut_band (pin_mem.mp hm')) he
    exact Prod.ext hc (Prod.ext hh ht)
  exact (Finset.card_image_of_injOn hi).trans pin_size

theorem pinsR_size : pinsR.card = 220 := by
  have hi : Set.InjOn (fun a : Bool × F × F => pinR a.1 a.2.1 a.2.2) ↑pinCodes := by
    rintro ⟨c,h,t⟩ hm ⟨c',h',t'⟩ hm' he
    obtain ⟨hc,ht,hh,_⟩ := marked_inj (reverse_band (cut_band (pin_mem.mp hm)))
      (reverse_band (cut_band (pin_mem.mp hm'))) he
    exact Prod.ext hc (Prod.ext hh ht)
  exact (Finset.card_image_of_injOn hi).trans pin_size

theorem pins_apart : Disjoint pinsC pinsR := by
  apply Finset.disjoint_left.mpr
  intro V hC hR
  obtain ⟨⟨c,h,t⟩,hc,rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨⟨d,x,y⟩,hd,he⟩ := Finset.mem_image.mp hR
  have hn := pin_mem.mp hc
  obtain ⟨_,hh,ht,hN⟩ := marked_inj (cut_band hn)
    (reverse_band (cut_band (pin_mem.mp hd))) he.symm
  apply cut_distinct hn
  rw [hN,← hh,← ht]

theorem pinned_double {V : Shore} (hv : V ∈ pinsC ∪ pinsR) : doubles V = 1 := by
  rcases Finset.mem_union.mp hv with h|h
  · obtain ⟨⟨c,x,y⟩,hn,rfl⟩ := Finset.mem_image.mp h
    exact (marked_data c (cut_band (pin_mem.mp hn))).2.2
  · obtain ⟨⟨c,x,y⟩,hn,rfl⟩ := Finset.mem_image.mp h
    exact (marked_data c (reverse_band (cut_band (pin_mem.mp hn)))).2.2

theorem pin_complement (b c : Bool) (T Y : Keys) (h t : F) :
    other (pairedRow b T Y,pinR c h t) = (pairedRow (!b) Y T,pinC (!c) h t) := by
  simp only [other,paired_swap,pinR_flip]

/-- Complementing a C pair exchanges present and omitted
row labels. This is a rank statement, not transport of prices. -/
theorem pin_transfer (q : C22ProjectiveRoot) (b c : Bool) {T Y : Keys} {h t : F}
    (ht : T.card = 3) (hy : Y.card = 3) (hne : h ≠ t) :
    (pairedRow b T Y,pinC c h t) ∈ sectorMasks q 2 ↔
      (pairedRow (!b) Y T,pinR (!c) h t) ∈ sectorMasks q 2 := by
  have hc := pinC_valid c hne
  have hr := pinR_valid (!c) hne
  have hh := eleven_compl q (three_data b ht hy).1 hc.1
  rw [paired_swap,pinC_flip] at hh
  rw [three_gate b ht hy hc,three_gate (!b) hy ht hr,hh]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
