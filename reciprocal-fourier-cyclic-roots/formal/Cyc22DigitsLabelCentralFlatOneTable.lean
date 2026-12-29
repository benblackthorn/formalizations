module

public import Cyc22DigitsLabelCentralFlatOneBook
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem one_inj : Set.InjOn decodeOne ↑oneBook := by
  rintro ⟨b,c,⟨u,v⟩,Y,C,T⟩ h ⟨b',c',⟨u',v'⟩,Y',C',T'⟩ h' he
  obtain ⟨hd,hy,hc,ht⟩ := one_mem.mp h
  obtain ⟨hd',hy',hc',ht'⟩ := one_mem.mp h'
  have hr : pairedRow b T Y = pairedRow b' T' Y' := congrArg Prod.fst he
  have hv : markedColumn c u v (restoreSet v u C) =
      markedColumn c' u' v' (restoreSet v' u' C') := congrArg Prod.snd he
  have ha : Y.card < (Tᶜ).card := by rw [hy,Finset.card_compl,ZMod.card,ht]; decide
  have ha' : Y'.card < (T'ᶜ).card := by rw [hy',Finset.card_compl,ZMod.card,ht']; decide
  obtain ⟨hb,hT,hY⟩ := place_unique (d := b) (e := b') ha ha' hr
  have ht₀ : T = T' := by rw [← compl_compl T,hT,compl_compl]
  obtain ⟨hp,hu,hv',hn⟩ :=
    marked_inj (restore_band hd (chart_bound hc)) (restore_band hd' (chart_bound hc')) hv
  subst u' v'
  have hc₀ : C = C' := by
    rw [← chart_restore hd C,hn,chart_restore hd]
  exact Prod.ext hb (Prod.ext hp (Prod.ext rfl (Prod.ext hY (Prod.ext hc₀ ht₀))))

theorem one_covers (q : C22ProjectiveRoot) : sectorMasks q 1 ⊆ oneBook.image decodeOne := by
  rintro ⟨U,V⟩ hm
  obtain ⟨b,c,u,v,N,s,t,y,z,m,hst,hyz,hr,hv,_⟩ := marked_labels hm
  rw [← hr,← hv] at hm
  have hc := chart_members.mpr (eligible_of_pair q ⟨_,_,from_marks m hst hyz hm⟩)
  refine Finset.mem_image.mpr ⟨(b,c,(u,v),{y,z},chart u v N,{s,t}),
    one_mem.mpr ⟨m.apart,Finset.card_pair hyz,hc,Finset.card_pair hst⟩,Prod.ext hr ?_⟩
  change markedColumn c u v (restoreSet v u (chart u v N)) = V
  rw [restore_chart m.apart,hv]

/-- The actual physical acceptance gate is tested before
either tariff or joint supplement is applied. -/
@[expose] def slotOne (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) (p : Masks) : ℤ :=
  if p ∈ sectorMasks q 1 then taggedPrice q f w p else 0

/-- One-hole contribution for a paired row and a marked column. -/
abbrev oneCell (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) (b c : Bool)
    (u v : F) (Y C T : Keys) :=
  slotOne q f w (pairedRow b T Y,markedColumn c u v (restoreSet v u C))

theorem one_table (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ) :
    (∑ p ∈ sectorMasks q 1, taggedPrice q f w p) =
    ∑ b : Bool, ∑ c : Bool, ∑ d ∈ doubleHole, ∑ Y ∈ keyPairs, ∑ C ∈ chartBank,
      ∑ T ∈ keyPairs, oneCell q f w b c d.1 d.2 Y C T := by
  have he : (oneBook.image decodeOne).filter (fun p => p ∈ sectorMasks q 1) =
      sectorMasks q 1 := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨And.right,fun hp => ⟨one_covers q hp,hp⟩⟩
  calc
    _ = ∑ p ∈ oneBook.image decodeOne, slotOne q f w p := by
      simp only [slotOne,← Finset.sum_filter,he]
    _ = ∑ a ∈ oneBook, slotOne q f w (decodeOne a) := Finset.sum_image one_inj
    _ = _ := oneBook_sum (fun a => slotOne q f w (decodeOne a))

/-- There is no factor of two for choosing the order of y,z.
Either orientation of Y gives a permutation of all the T's. -/
abbrev routed (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ)
    (b c : Bool) (u v y z : F) (C T : Keys) :=
  oneCell q f w b c u v {y,z} C (restoreSet y z T)

theorem route_omissions (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) (w : ℤ)
    (b c : Bool) (u v : F) {y z : F} (hyz : y ≠ z) (C : Keys) :
    (∑ T ∈ keyPairs, oneCell q f w b c u v {y,z} C T) =
      ∑ T ∈ keyPairs, routed q f w b c u v y z C T :=
  reprice_pairs hyz (oneCell q f w b c u v {y,z} C)

theorem restore_two (y z s t : F) :
    restoreSet y z {s,t} = {unrule y z s,unrule y z t} := by
  rw [restoreSet,Finset.image_insert,Finset.image_singleton]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
