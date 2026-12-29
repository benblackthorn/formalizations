module

public import Cyc22DigitsLabelCentralFlatPrice
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

/-- Row and column masks recovered from a zero-case address. -/
@[expose] def decodeZero (a : ZeroInput) : Masks :=
  (pairedRow a.1 a.2.2.2 a.2.2.1,physicalColumn a.2.1)

theorem book_inj : Set.InjOn decodeZero ↑zeroBook := by
  rintro ⟨b,p,Y,T⟩ h ⟨c,p',Y',T'⟩ h' he
  obtain ⟨hy,ht⟩ := book_mem.mp h
  obtain ⟨hy',ht'⟩ := book_mem.mp h'
  have hr : pairedRow b T Y = pairedRow c T' Y' := congrArg Prod.fst he
  have hc : physicalColumn p = physicalColumn p' := congrArg Prod.snd he
  have ha : Y.card < (Tᶜ).card := by rw [hy,Finset.card_compl,ZMod.card,ht]; decide
  have ha' : Y'.card < (T'ᶜ).card := by rw [hy',Finset.card_compl,ZMod.card,ht']; decide
  obtain ⟨hb,hT,hY⟩ := place_unique (d := b) (e := c) ha ha' hr
  have ht₀ : T = T' := by rw [← compl_compl T,hT,compl_compl]
  exact Prod.ext hb (Prod.ext (physical_inj hc) (Prod.ext hY ht₀))

theorem book_covers (q : C22ProjectiveRoot) : sectorMasks q 0 ⊆ zeroBook.image decodeZero := by
  rintro ⟨U,V⟩ hm
  obtain ⟨b,p,s,t,y,z,hst,hyz,hr,hv,_,_⟩ := zero_parameters hm
  exact Finset.mem_image.mpr ⟨(b,p,{y,z},{s,t}),
    book_mem.mpr ⟨Finset.card_pair hyz,Finset.card_pair hst⟩,Prod.ext hr hv⟩

/-- Change of variables on actual labelled masks. The book is
larger than the valid sector, and slotPrice is zero outside it. -/
theorem book_sum (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) :
    (∑ m ∈ sectorMasks q 0, taggedPrice q f w m) =
    ∑ b : Bool, ∑ p : ColumnCode, ∑ Y ∈ keyPairs, ∑ T ∈ keyPairs,
      slotPrice q f w (pairedRow b T Y,physicalColumn p) := by
  have he : (zeroBook.image decodeZero).filter (fun m => m ∈ sectorMasks q 0) =
      sectorMasks q 0 := by
    ext m
    rw [Finset.mem_filter]
    exact ⟨And.right,fun hm => ⟨book_covers q hm,hm⟩⟩
  calc
    _ = ∑ m ∈ zeroBook.image decodeZero, slotPrice q f w m := by
      simp only [slotPrice,← Finset.sum_filter,he]
    _ = ∑ a ∈ zeroBook, slotPrice q f w (decodeZero a) := Finset.sum_image book_inj
    _ = _ := zeroBook_sum (fun a => slotPrice q f w (decodeZero a))

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
