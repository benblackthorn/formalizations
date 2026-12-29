module

public import Cyc22PaleyBandEightTieParameters
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

public section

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

/-- Images of the punctured-level mask parameters. -/
@[expose] def levelFamily := Finset.univ.image levelMask
/-- Images of the exceptional cross mask parameters. -/
@[expose] def crossFamily := Finset.univ.image crossMask

theorem level_inj : Function.Injective levelMask := by
  rintro ⟨⟨y,z⟩,b,s,u,v⟩ ⟨⟨w,a⟩,c,t,x,l⟩ he
  obtain ⟨hy,hz,hb,_,hs,hu,hv⟩ := read_original
    (y := y) (z := z) (b := b) (y' := w) (z' := a) (b' := c)
    (K := removeFifth (-s.val)) (L := removeFifth (-t.val))
    (unit_key s) (unit_key t) (other_ok v) (other_ok l)
    (.inl rfl) (.inl rfl) he
  have hs' : s = t := Subtype.ext hs
  have hu' : u = x := Subtype.ext hu
  subst x
  have hv' : v = l := Subtype.ext hv
  rw [hy,hz,hb,hs',hv']

theorem cross_inj : Function.Injective crossMask := by
  rintro ⟨⟨y,z⟩,b,s,u⟩ ⟨⟨w,a⟩,c,t,x⟩ he
  obtain ⟨hy,hz,hb,_,hs,hu,_⟩ := read_original
    (y := y) (z := z) (b := b) (y' := w) (z' := a) (b' := c)
    (K := exceptional s.val) (L := exceptional t.val)
    (unit_key s) (unit_key t) (opposite_self (unit_key u)) (opposite_self (unit_key x))
    (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) he
  have hs' : s = t := Subtype.ext hs
  have hu' : u = x := Subtype.ext hu
  rw [hy,hz,hb,hs',hu']

attribute [local irreducible] levelFamily crossFamily

private theorem families_apart {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → γ) (g : β → γ) (sep : ∀ x y, f x ≠ g y) :
    Disjoint (Finset.univ.image f) (Finset.univ.image g) := by
  refine Finset.disjoint_left.mpr fun _ hf hg => ?_
  obtain ⟨x,_,he⟩ := Finset.mem_image.mp hf
  obtain ⟨y,_,he'⟩ := Finset.mem_image.mp hg
  exact sep x y (he.trans he'.symm)

private theorem level_cross_neq (p : LevelTag) (q : CrossTag) : levelMask p ≠ crossMask q := by
  rcases p with ⟨⟨y,z⟩,b,s,u,v⟩
  rcases q with ⟨⟨w,a⟩,c,t,x⟩
  intro he
  have h := read_original (y := y) (z := z) (b := b) (y' := w) (z' := a) (b' := c)
    (K := removeFifth (-s.val)) (L := exceptional t.val)
    (unit_key s) (unit_key t) (other_ok v) (opposite_self (unit_key x))
    (.inl rfl) (.inr ⟨rfl,rfl⟩) he
  exact distinct_keys (neg_ne_zero.mpr (unit_key s)) h.2.2.2.1

theorem separate_families : Disjoint levelFamily crossFamily := by
  unfold levelFamily crossFamily
  exact families_apart levelMask crossMask level_cross_neq

theorem level_card : levelFamily.card = 121000 := by
  rw [levelFamily,Finset.card_image_of_injective _ level_inj,Finset.card_univ,level_tag_card]

theorem cross_card : crossFamily.card = 24200 := by
  rw [crossFamily,Finset.card_image_of_injective _ cross_inj,Finset.card_univ,cross_tag_card]

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
